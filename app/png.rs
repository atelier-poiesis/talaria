//! Smallest possible PNG encoder: 24-bit colour, no filtering, stored (uncompressed) deflate blocks.

const fn crc_table() -> [u32; 256] {
    let mut t = [0; 256];
    let mut n = 0;
    while n < 256 {
        let mut c = n as u32;
        let mut k = 0;
        while k < 8 {
            c = if c & 1 != 0 { 0xEDB8_8320 ^ (c >> 1) } else { c >> 1 };
            k += 1;
        }
        t[n] = c;
        n += 1;
    }
    t
}
static CRC: [u32; 256] = crc_table();

fn chunk(out: &mut Vec<u8>, kind: &[u8; 4], data: &[u8]) {
    out.extend((data.len() as u32).to_be_bytes());
    let crc = kind.iter().chain(data).fold(u32::MAX, |c, &b| CRC[((c ^ u32::from(b)) & 255) as usize] ^ (c >> 8));
    out.extend(kind);
    out.extend(data);
    out.extend((!crc).to_be_bytes());
}

/// `px`: rows of 0xAARRGGBB from the top; alpha is dropped.
pub fn encode(px: &[u32], w: usize) -> Vec<u8> {
    const MAX_STORED: usize = 65535;
    let w = w.max(1);
    let h = px.len() / w;
    let mut raw = Vec::with_capacity(h * (w * 3 + 1));
    for row in px.chunks_exact(w) {
        raw.push(0); // filter: none
        raw.extend(row.iter().flat_map(|p| [(p >> 16) as u8, (p >> 8) as u8, *p as u8]));
    }
    let mut z = vec![0x78, 0x01];
    let mut blocks = raw.chunks(MAX_STORED).peekable();
    while let Some(b) = blocks.next() {
        z.push(blocks.peek().is_none().into());
        z.extend((b.len() as u16).to_le_bytes());
        z.extend((!(b.len() as u16)).to_le_bytes());
        z.extend(b);
    }
    let (a, b) = raw.iter().fold((1u32, 0u32), |(a, b), &v| {
        let a = (a + u32::from(v)) % 65521;
        (a, (b + a) % 65521)
    });
    z.extend((b << 16 | a).to_be_bytes());

    let mut head = Vec::with_capacity(13);
    head.extend((w as u32).to_be_bytes());
    head.extend((h as u32).to_be_bytes());
    head.extend([8, 2, 0, 0, 0]); // 8 bits per channel, RGB
    let mut out = b"\x89PNG\r\n\x1a\n".to_vec();
    chunk(&mut out, b"IHDR", &head);
    chunk(&mut out, b"IDAT", &z);
    chunk(&mut out, b"IEND", &[]);
    out
}
