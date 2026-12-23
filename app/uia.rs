//! Minimal IUIAutomation client through hand-declared vtables.
//! One bulk query per attempt; only what the hint filter needs is cached (docs/PERF.md explains why).
use crate::ffi::*;
use std::ffi::c_void;
use std::mem::transmute_copy;
use std::ptr::{null_mut, NonNull};
use std::sync::{Mutex, OnceLock, PoisonError};
use talaria_core::geom::Rect;
use talaria_core::hints::{Elem, EXPAND, INVOKE, SELECT, TOGGLE};

const CLSID_CUIAUTOMATION: GUID = GUID(0xff48dba4, 0x60ef, 0x4201, [0xaa, 0x87, 0x54, 0x10, 0x3e, 0xef, 0x59, 0x4e]);
const IID_IUIAUTOMATION: GUID = GUID(0x30cbe57d, 0xd9d0, 0x452a, [0xab, 0x13, 0x7a, 0xc5, 0xac, 0x48, 0x25, 0xee]);
const CLSCTX_INPROC_SERVER: u32 = 1;
const E_POINTER: HRESULT = 0x8000_4003_u32 as HRESULT;

// Vtable slots, counted after the three IUnknown methods.
const AUTOMATION_ELEMENT_FROM_HANDLE_BUILD_CACHE: usize = 7;
const AUTOMATION_CREATE_CACHE_REQUEST: usize = 17;
const AUTOMATION_CREATE_PROPERTY_CONDITION: usize = 20;
const AUTOMATION_CREATE_AND_CONDITION: usize = 22;
const AUTOMATION_CREATE_OR_CONDITION: usize = 25;
const CACHE_REQUEST_ADD_PROPERTY: usize = 0;
const ARRAY_GET_LENGTH: usize = 0;
const ARRAY_GET_ELEMENT: usize = 1;
const ELEMENT_FIND_ALL_BUILD_CACHE: usize = 5;
const ELEMENT_GET_CURRENT_PROPERTY_VALUE: usize = 7;
const ELEMENT_GET_CACHED_PROPERTY_VALUE: usize = 9;
const ELEMENT_GET_CURRENT_PATTERN: usize = 13;
const ELEMENT_GET_CLICKABLE_POINT: usize = 81;
/// Invoke(), Toggle(), Select() and Expand() are each the first method of their interface.
const PATTERN_ACT: usize = 0;

const TREE_SCOPE_DESCENDANTS: i32 = 4;
const P_BOUNDING: i32 = 30001;
const P_CONTROL_TYPE: i32 = 30003;
const P_NAME: i32 = 30005;
const P_FOCUSABLE: i32 = 30009;
const P_ENABLED: i32 = 30010;
const P_OFFSCREEN: i32 = 30022;
/// Is*PatternAvailable property and the bit it sets in `Elem::pats`.
const P_PATTERNS: [(i32, u8); 4] = [(30031, INVOKE), (30041, TOGGLE), (30036, SELECT), (30028, EXPAND)];

/// Button, Hyperlink, MenuItem, TabItem, ListItem, TreeItem, CheckBox, RadioButton, ComboBox, Edit, SplitButton, DataItem, HeaderItem.
const CLICKABLE_KINDS: [i32; 13] = [50000, 50005, 50011, 50019, 50007, 50024, 50002, 50013, 50003, 50004, 50031, 50029, 50035];

/// (pattern id, interface id)
type Pattern = (i32, GUID);
const PAT_INVOKE: Pattern = (10000, GUID(0xfb377fbe, 0x8ea6, 0x46d5, [0x9c, 0x73, 0x64, 0x99, 0x64, 0x2d, 0x30, 0x59]));
const PAT_TOGGLE: Pattern = (10015, GUID(0x94cf8058, 0x9b8d, 0x4ab9, [0x8b, 0xfd, 0x4c, 0xd0, 0xa3, 0x3c, 0x8c, 0x70]));
const PAT_SELECT: Pattern = (10010, GUID(0xa8efa66a, 0x0fda, 0x421a, [0x91, 0x94, 0x38, 0x02, 0x1f, 0x35, 0x78, 0xea]));
const PAT_EXPAND: Pattern = (10005, GUID(0x619be086, 0x1f4e, 0x4ee4, [0xba, 0xfa, 0x21, 0x01, 0x28, 0x73, 0x87, 0x30]));

const VT_I4: u16 = 3;
const VT_BSTR: u16 = 8;
const VT_BOOL: u16 = 11;
const VT_ARRAY_OF_R8: u16 = 0x2005;

type Raw = *mut c_void;

#[link(name = "ole32", kind = "raw-dylib")]
unsafe extern "system" {
    fn CoCreateInstance(class: *const GUID, outer: Raw, context: u32, iid: *const GUID, out: *mut Raw) -> HRESULT;
    fn CoIncrementMTAUsage(cookie: *mut Raw) -> HRESULT;
}

#[link(name = "oleaut32", kind = "raw-dylib")]
unsafe extern "system" {
    fn SysStringLen(s: *const u16) -> u32;
    fn VariantClear(v: *mut Variant) -> HRESULT;
}

fn check(hr: HRESULT) -> Result<(), HRESULT> {
    if hr < 0 {
        Err(hr)
    } else {
        Ok(())
    }
}

/// An owned reference to a COM object.
struct Com(NonNull<c_void>);

// SAFETY: every object here lives in the MTA and is free-threaded; its reference count is atomic.
unsafe impl Send for Com {}
// SAFETY: as above; UI Automation client objects may be called from several MTA threads at once.
unsafe impl Sync for Com {}

impl Com {
    /// Runs a call that hands out a new reference through its out parameter (which may stay null).
    fn receive(call: impl FnOnce(*mut Raw) -> HRESULT) -> Result<Option<Com>, HRESULT> {
        let mut p = null_mut();
        check(call(&mut p))?;
        Ok(NonNull::new(p).map(Com))
    }

    fn require(call: impl FnOnce(*mut Raw) -> HRESULT) -> Result<Com, HRESULT> {
        Com::receive(call)?.ok_or(E_POINTER)
    }

    fn raw(&self) -> Raw {
        self.0.as_ptr()
    }

    /// Entry `index` of the whole vtable (0..3 = IUnknown).
    /// # Safety
    /// `F` must be the `extern "system"` fn pointer type of that entry in the interface this pointer was obtained for.
    unsafe fn entry<F: Copy>(&self, index: usize) -> F {
        // SAFETY: a COM pointer points to its vtable pointer; the caller vouches for the entry and its type.
        unsafe { transmute_copy(&*(*self.raw().cast::<*const Raw>()).add(index)) }
    }
}

/// `call!(object, SLOT(argument types), arguments)`: calls a method by its slot, counted after IUnknown. Unsafe: slot and types must match.
macro_rules! call {
    ($com:expr, $slot:ident($($t:ty),*) $(, $a:expr)*) => {
        $com.entry::<unsafe extern "system" fn(Raw $(, $t)*) -> HRESULT>(3 + $slot)($com.raw() $(, $a)*)
    };
}

impl Drop for Com {
    fn drop(&mut self) {
        // SAFETY: IUnknown::Release is entry 2 of every COM vtable, and this value owns one reference.
        unsafe { self.entry::<unsafe extern "system" fn(Raw) -> u32>(2)(self.raw()) };
    }
}

/// SAFEARRAY with one dimension.
#[repr(C)]
struct SafeArray {
    dims: u16,
    features: u16,
    elem_size: u32,
    locks: u32,
    data: *const f64,
    count: u32,
    lower: i32,
}

#[repr(C)]
union Value {
    int: i32,
    boolean: i16,
    text: *const u16,
    array: *const SafeArray,
    whole: [usize; 2],
}

/// VARIANT; cleared on drop.
#[repr(C)]
struct Variant {
    vt: u16,
    reserved: [u16; 3],
    value: Value,
}

impl Variant {
    fn new(vt: u16, value: Value) -> Variant {
        Variant { vt, reserved: [0; 3], value }
    }

    fn empty() -> Variant {
        Variant::new(0, Value { whole: [0; 2] })
    }

    fn of_bool(b: bool) -> Variant {
        Variant::new(VT_BOOL, Value { boolean: -i16::from(b) })
    }

    fn of_int(i: i32) -> Variant {
        Variant::new(VT_I4, Value { int: i })
    }

    fn as_bool(&self) -> bool {
        // SAFETY: the tag says which member is set.
        self.vt == VT_BOOL && unsafe { self.value.boolean } != 0
    }

    fn as_int(&self) -> Option<i32> {
        if self.vt != VT_I4 {
            return None;
        }
        // SAFETY: the tag says which member is set.
        Some(unsafe { self.value.int })
    }

    fn as_text(&self) -> Option<String> {
        if self.vt != VT_BSTR {
            return None;
        }
        // SAFETY: the tag says which member is set.
        let s = unsafe { self.value.text };
        if s.is_null() {
            return None;
        }
        // SAFETY: a non-null BSTR, owned by this variant, holds SysStringLen units.
        Some(String::from_utf16_lossy(unsafe { std::slice::from_raw_parts(s, SysStringLen(s) as usize) }))
    }

    /// Four doubles: left, top, width, height.
    fn as_rect(&self) -> Option<Rect> {
        if self.vt != VT_ARRAY_OF_R8 {
            return None;
        }
        // SAFETY: the tag says which member is set; the array belongs to this variant.
        let a = unsafe { self.value.array.as_ref() }?;
        if a.dims != 1 || a.elem_size != 8 || a.count < 4 || a.data.is_null() {
            return None;
        }
        // SAFETY: at least four doubles, as just checked.
        let [x, y, w, h] = unsafe { *a.data.cast::<[f64; 4]>() };
        // half to even; the casts saturate, the core copes with any rect
        let px = |v: f64| v.round_ties_even() as i32;
        Some(Rect { l: px(x), t: px(y), r: px(x + w), b: px(y + h) })
    }
}

impl Drop for Variant {
    fn drop(&mut self) {
        // SAFETY: always an initialised VARIANT that owns its content.
        unsafe { VariantClear(self) };
    }
}

/// Everything that is built once per process.
struct Client {
    automation: Com,
    cache: Com,
    /// On screen and enabled.
    plain: Com,
    /// The same, and of a clickable control type or with one of the four patterns (the core's filter, evaluated by the provider).
    clickable: Com,
}

impl Client {
    fn new() -> Result<Client, HRESULT> {
        join_mta()?;
        // SAFETY: the ids and the out pointer are valid for the call.
        let automation = Com::require(|out| unsafe {
            CoCreateInstance(&CLSID_CUIAUTOMATION, null_mut(), CLSCTX_INPROC_SERVER, &IID_IUIAUTOMATION, out)
        })?;
        // SAFETY: IUIAutomation::CreateCacheRequest(out).
        let cache = Com::require(|out| unsafe { call!(automation, AUTOMATION_CREATE_CACHE_REQUEST(*mut Raw), out) })?;
        for id in [P_BOUNDING, P_CONTROL_TYPE, P_FOCUSABLE].into_iter().chain(P_PATTERNS.map(|p| p.0)) {
            // SAFETY: IUIAutomationCacheRequest::AddProperty(id).
            check(unsafe { call!(cache, CACHE_REQUEST_ADD_PROPERTY(i32), id) })?;
        }

        let property = |id: i32, value: Variant| {
            // SAFETY: IUIAutomation::CreatePropertyCondition(id, VARIANT by value, out); the VARIANT holds no pointer.
            Com::require(|out| unsafe { call!(automation, AUTOMATION_CREATE_PROPERTY_CONDITION(i32, Variant, *mut Raw), id, value, out) })
        };
        let and = |a: &Com, b: &Com| {
            // SAFETY: IUIAutomation::CreateAndCondition(a, b, out).
            Com::require(|out| unsafe { call!(automation, AUTOMATION_CREATE_AND_CONDITION(Raw, Raw, *mut Raw), a.raw(), b.raw(), out) })
        };
        let or = |a: &Com, b: &Com| {
            // SAFETY: IUIAutomation::CreateOrCondition(a, b, out).
            Com::require(|out| unsafe { call!(automation, AUTOMATION_CREATE_OR_CONDITION(Raw, Raw, *mut Raw), a.raw(), b.raw(), out) })
        };
        let plain = and(&property(P_OFFSCREEN, Variant::of_bool(false))?, &property(P_ENABLED, Variant::of_bool(true))?)?;
        let mut any = property(P_CONTROL_TYPE, Variant::of_int(CLICKABLE_KINDS[0]))?;
        for kind in &CLICKABLE_KINDS[1..] {
            any = or(&any, &property(P_CONTROL_TYPE, Variant::of_int(*kind))?)?;
        }
        for (id, _) in P_PATTERNS {
            any = or(&any, &property(id, Variant::of_bool(true))?)?;
        }
        let clickable = and(&plain, &any)?;
        Ok(Client { automation, cache, plain, clickable })
    }

    fn get() -> Result<&'static Client, HRESULT> {
        static CLIENT: OnceLock<Client> = OnceLock::new();
        static BUILDING: Mutex<()> = Mutex::new(());
        if let Some(c) = CLIENT.get() {
            return Ok(c);
        }
        // an activation that arrives during the warm-up waits for its client instead of building a second one
        let _building = BUILDING.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(c) = CLIENT.get() {
            return Ok(c);
        }
        let client = Client::new()?;
        Ok(CLIENT.get_or_init(|| client))
    }
}

/// Keeps the MTA alive for the life of the process. Threads that never initialise COM themselves then belong to it, so a worker has
/// nothing to undo when it ends, and the shared client cannot outlive its apartment.
fn join_mta() -> Result<(), HRESULT> {
    static JOINED: OnceLock<HRESULT> = OnceLock::new();
    check(*JOINED.get_or_init(|| {
        let mut cookie = null_mut();
        // SAFETY: the out pointer is valid; the cookie is not kept because the usage is never given back.
        unsafe { CoIncrementMTAUsage(&mut cookie) }
    }))
}

/// Joins the process-wide MTA; call once on every thread that touches UIA.
pub fn enter_mta() {
    let _ = join_mta(); // the first query reports a failure
}

/// All matching descendants of the window. `src` of each Elem indexes the returned references.
pub fn query(h: HWND, clickable_only: bool) -> Result<(Vec<Elem>, Vec<ElemRef>), HRESULT> {
    let Client { automation, cache, plain, clickable } = Client::get()?;
    let condition = if clickable_only { clickable } else { plain };
    // SAFETY: IUIAutomation::ElementFromHandleBuildCache(window, cache request, out).
    let window = Com::require(|out| unsafe {
        call!(automation, AUTOMATION_ELEMENT_FROM_HANDLE_BUILD_CACHE(HWND, Raw, *mut Raw), h, cache.raw(), out)
    })?;
    let scope = TREE_SCOPE_DESCENDANTS;
    // SAFETY: IUIAutomationElement::FindAllBuildCache(scope, condition, cache request, out).
    let found = Com::receive(|out| unsafe {
        call!(window, ELEMENT_FIND_ALL_BUILD_CACHE(i32, Raw, Raw, *mut Raw), scope, condition.raw(), cache.raw(), out)
    })?;
    let Some(found) = found else { return Ok((Vec::new(), Vec::new())) };
    let mut len = 0;
    // SAFETY: IUIAutomationElementArray::get_Length(out).
    check(unsafe { call!(found, ARRAY_GET_LENGTH(*mut i32), &mut len) })?;
    let mut elems = Vec::with_capacity(len.max(0) as usize);
    let mut refs = Vec::with_capacity(len.max(0) as usize);
    for i in 0..len {
        // SAFETY: IUIAutomationElementArray::GetElement(index, out).
        let e = ElemRef(Com::require(|out| unsafe { call!(found, ARRAY_GET_ELEMENT(i32, *mut Raw), i, out) })?);
        // an element without usable bounds, or one that vanished meanwhile, is skipped
        if let Some(elem) = e.read(refs.len() as u32) {
            elems.push(elem);
            refs.push(e);
        }
    }
    Ok((elems, refs))
}

/// A live element (owned COM reference, usable from any thread that joined the MTA).
pub struct ElemRef(Com);

impl ElemRef {
    fn cached(&self, id: i32) -> Option<Variant> {
        let mut v = Variant::empty();
        // SAFETY: IUIAutomationElement::GetCachedPropertyValue(id, VARIANT out).
        check(unsafe { call!(self.0, ELEMENT_GET_CACHED_PROPERTY_VALUE(i32, *mut Variant), id, &mut v) }).ok()?;
        Some(v)
    }

    /// The cached properties as an `Elem`.
    fn read(&self, src: u32) -> Option<Elem> {
        let rect = self.cached(P_BOUNDING)?.as_rect()?;
        let kind = self.cached(P_CONTROL_TYPE)?.as_int().unwrap_or(0) as u32;
        let focusable = self.cached(P_FOCUSABLE)?.as_bool();
        let mut pats = 0;
        for (id, bit) in P_PATTERNS {
            if self.cached(id)?.as_bool() {
                pats |= bit;
            }
        }
        Some(Elem { rect, kind, pats, focusable, src })
    }

    /// Asks the live element; "" if it is gone.
    pub fn name(&self) -> String {
        let mut v = Variant::empty();
        // SAFETY: IUIAutomationElement::GetCurrentPropertyValue(id, VARIANT out).
        let hr = unsafe { call!(self.0, ELEMENT_GET_CURRENT_PROPERTY_VALUE(i32, *mut Variant), P_NAME, &mut v) };
        check(hr).ok().and_then(|()| v.as_text()).unwrap_or_default()
    }

    pub fn clickable_point(&self) -> Option<(i32, i32)> {
        let (mut p, mut got) = (POINT::default(), 0);
        // SAFETY: IUIAutomationElement::GetClickablePoint(point out, BOOL out).
        let hr = unsafe { call!(self.0, ELEMENT_GET_CLICKABLE_POINT(*mut POINT, *mut BOOL), &mut p, &mut got) };
        (hr == 0 && got != 0).then_some((p.x, p.y))
    }

    /// The live pattern object, `None` if the element does not have it.
    fn pattern(&self, (id, iid): Pattern) -> Option<Com> {
        // SAFETY: IUIAutomationElement::GetCurrentPattern(id, out).
        let object = Com::receive(|out| unsafe { call!(self.0, ELEMENT_GET_CURRENT_PATTERN(i32, *mut Raw), id, out) }).ok()??;
        // SAFETY: IUnknown::QueryInterface is entry 0 of every COM vtable; both pointers are valid for the call.
        Com::receive(|out| unsafe {
            object.entry::<unsafe extern "system" fn(Raw, *const GUID, *mut Raw) -> HRESULT>(0)(object.raw(), &iid, out)
        })
        .ok()?
    }

    /// Runs the action of the first of these patterns that the element has.
    fn act(&self, patterns: &[Pattern]) -> bool {
        patterns.iter().find_map(|p| self.pattern(*p)).is_some_and(|p| {
            // SAFETY: the first method of each of the four pattern interfaces takes no arguments.
            check(unsafe { call!(p, PATTERN_ACT()) }).is_ok()
        })
    }

    pub fn invoke(&self) -> bool {
        self.act(&[PAT_INVOKE])
    }

    pub fn select(&self) -> bool {
        self.act(&[PAT_SELECT])
    }

    /// First available of Invoke, Toggle, SelectionItem, ExpandCollapse.
    pub fn any_pattern(&self) -> bool {
        self.act(&[PAT_INVOKE, PAT_TOGGLE, PAT_SELECT, PAT_EXPAND])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn threads_share_one_client_and_a_missing_window_is_an_error() {
        let ask = || {
            enter_mta();
            let client: *const Client = Client::get().unwrap();
            (client as usize, query(0, false).is_err(), query(0x7fff_fff0, true).is_err())
        };
        let other = std::thread::spawn(ask).join().unwrap();
        assert_eq!(ask(), other);
        assert!(other.1 && other.2);
    }

    #[test]
    fn variants_only_read_as_their_own_type() {
        let (yes, seven) = (Variant::of_bool(true), Variant::of_int(7));
        assert!(yes.as_bool() && yes.as_int().is_none() && yes.as_rect().is_none() && yes.as_text().is_none());
        assert!(!seven.as_bool() && seven.as_int() == Some(7) && seven.as_rect().is_none() && seven.as_text().is_none());
        assert_eq!(size_of::<Variant>(), 24);
    }
}
