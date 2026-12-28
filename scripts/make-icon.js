'use strict';
// Generates assets/icon.svg, assets/icon.png (512x512) and assets/icon.ico (16-256, PNG-compressed entries) for Talaria, and
// assets/icon-light.svg and .ico (dark figure on a light tile, for light taskbars).
// Offscreen render, no window shown. Run with any Electron install:
//   npx electron scripts/make-icon.js
// The generated files are committed, so normal builds never need electron.
const { app, BrowserWindow } = require('electron');
const fs = require('fs');
const path = require('path');

const OUT = path.join(__dirname, '..', 'assets');
const BG = '#1C2021';
const ACCENT = '#F93F2D';

// Dark rounded square with an ancient wooden winged sandal (Talaria): plank sole, leather straps, swept heel wing, one thin accent line.
const WHITE = '#F4F5F2';
const svg = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 512 512" width="512" height="512">
  <rect x="16" y="16" width="480" height="480" rx="108" fill="#1C2021"/>
  <g transform="translate(256 256) scale(1.1053) translate(66.6 127.0)">
  <g transform="translate(-23.0 -112.2) rotate(12) scale(0.8800 0.8800) translate(-388 -250)">
    <path fill="#F4F5F2" d="M384 214 C366 120 402 30 476 4 L462 68 L514 92 L468 142 L506 184 C480 246 432 284 392 288 Z"/>
    <path d="M462 72 L430 138 M470 148 L438 214" fill="none" stroke="#1C2021" stroke-width="7.20" stroke-linecap="round"/>
    <path d="M406 206 C396 130 422 58 464 30" fill="none" stroke="#F93F2D" stroke-width="9.25" stroke-linecap="round"/>
  </g>
  <defs><path id="fb" d="M0.0 0.0 L3.6 -12.0 L6.0 -22.2 L6.9 -30.3 L6.3 -36.5 L4.8 -41.2 L2.5 -45.0 L-0.3 -48.0 L-3.3 -50.7 L-6.4 -53.3 L-9.6 -55.8 L-12.8 -58.2 L-16.2 -60.5 L-19.7 -62.5 L-23.3 -64.4 L-27.0 -66.2 L-30.6 -68.0 L-34.3 -69.8 L-38.0 -71.6 L-41.7 -73.4 L-45.4 -75.2 L-49.0 -77.0 L-52.7 -78.7 L-56.4 -80.6 L-60.0 -82.5 L-63.5 -84.5 L-66.8 -86.8 L-69.9 -89.4 L-73.0 -92.1 L-75.9 -94.8 L-78.9 -97.6 L-81.9 -100.4 L-84.8 -103.2 L-87.8 -106.0 L-90.8 -108.8 L-93.7 -111.6 L-96.7 -114.4 L-99.6 -117.2 L-102.6 -119.9 L-105.6 -122.8 L-108.5 -125.6 L-111.4 -128.5 L-114.2 -131.4 L-117.1 -134.4 L-119.9 -137.3 L-122.8 -140.3 L-125.6 -143.3 L-128.4 -146.2 L-131.3 -149.2 L-134.1 -152.1 L-137.0 -155.1 L-140.0 -157.8 L-143.1 -160.3 L-146.6 -162.5 L-150.2 -164.3 L-154.0 -166.0 L-157.7 -167.7 L-161.5 -169.4 L-165.3 -171.0 L-169.2 -172.5 L-173.3 -173.7 L-177.8 -174.4 L-182.6 -174.6 L-187.6 -174.5 L-192.8 -174.1 L-198.5 -173.1 L-205.1 -171.0 L-212.7 -167.2 L-221.4 -162.1 L-230.6 -156.2 L-240.0 -150.0 L-240.0 -150.0 L-242.6 -139.5 L-244.9 -129.3 L-246.7 -119.9 L-247.5 -111.9 L-247.2 -105.4 L-246.0 -100.2 L-244.4 -95.5 L-242.6 -91.1 L-240.5 -87.1 L-238.1 -83.5 L-235.4 -80.4 L-232.4 -77.6 L-229.4 -74.9 L-226.3 -72.3 L-223.2 -69.7 L-220.1 -67.1 L-216.8 -64.7 L-213.4 -62.5 L-209.8 -60.7 L-205.9 -59.2 L-201.9 -57.9 L-197.9 -56.5 L-193.9 -55.2 L-189.8 -53.9 L-185.8 -52.6 L-181.8 -51.2 L-177.8 -49.9 L-173.8 -48.6 L-169.8 -47.2 L-165.8 -45.8 L-161.9 -44.4 L-158.0 -42.9 L-154.1 -41.4 L-150.2 -39.9 L-146.3 -38.4 L-142.4 -36.9 L-138.5 -35.4 L-134.6 -33.9 L-130.7 -32.4 L-126.8 -30.9 L-122.9 -29.4 L-119.0 -27.9 L-115.2 -26.4 L-111.5 -24.6 L-108.0 -22.6 L-104.6 -20.4 L-101.3 -18.0 L-98.1 -15.5 L-95.0 -13.0 L-91.8 -10.6 L-88.6 -8.1 L-85.4 -5.6 L-82.3 -3.1 L-79.1 -0.6 L-75.9 1.9 L-72.7 4.4 L-69.5 6.8 L-66.1 9.0 L-62.6 11.1 L-59.0 12.9 L-55.3 14.7 L-51.5 16.4 L-47.7 18.0 L-43.6 19.2 L-39.1 19.8 L-33.8 19.3 L-27.4 17.4 L-19.8 13.7 L-10.5 7.7 L-0.0 0.0 Z"/></defs>
  <g fill="#C9CCC4"><use href="#fb" y="0"/><use href="#fb" y="3"/><use href="#fb" y="6"/><use href="#fb" y="9"/><use href="#fb" y="12"/><use href="#fb" y="15"/><use href="#fb" y="18"/><use href="#fb" y="21"/><use href="#fb" y="24"/><use href="#fb" y="27"/><use href="#fb" y="30"/><use href="#fb" y="33"/></g>
  <path d="M0.0 0.0 L3.6 -12.0 L6.0 -22.2 L6.9 -30.3 L6.3 -36.5 L4.8 -41.2 L2.5 -45.0 L-0.3 -48.0 L-3.3 -50.7 L-6.4 -53.3 L-9.6 -55.8 L-12.8 -58.2 L-16.2 -60.5 L-19.7 -62.5 L-23.3 -64.4 L-27.0 -66.2 L-30.6 -68.0 L-34.3 -69.8 L-38.0 -71.6 L-41.7 -73.4 L-45.4 -75.2 L-49.0 -77.0 L-52.7 -78.7 L-56.4 -80.6 L-60.0 -82.5 L-63.5 -84.5 L-66.8 -86.8 L-69.9 -89.4 L-73.0 -92.1 L-75.9 -94.8 L-78.9 -97.6 L-81.9 -100.4 L-84.8 -103.2 L-87.8 -106.0 L-90.8 -108.8 L-93.7 -111.6 L-96.7 -114.4 L-99.6 -117.2 L-102.6 -119.9 L-105.6 -122.8 L-108.5 -125.6 L-111.4 -128.5 L-114.2 -131.4 L-117.1 -134.4 L-119.9 -137.3 L-122.8 -140.3 L-125.6 -143.3 L-128.4 -146.2 L-131.3 -149.2 L-134.1 -152.1 L-137.0 -155.1 L-140.0 -157.8 L-143.1 -160.3 L-146.6 -162.5 L-150.2 -164.3 L-154.0 -166.0 L-157.7 -167.7 L-161.5 -169.4 L-165.3 -171.0 L-169.2 -172.5 L-173.3 -173.7 L-177.8 -174.4 L-182.6 -174.6 L-187.6 -174.5 L-192.8 -174.1 L-198.5 -173.1 L-205.1 -171.0 L-212.7 -167.2 L-221.4 -162.1 L-230.6 -156.2 L-240.0 -150.0 L-240.0 -150.0 L-242.6 -139.5 L-244.9 -129.3 L-246.7 -119.9 L-247.5 -111.9 L-247.2 -105.4 L-246.0 -100.2 L-244.4 -95.5 L-242.6 -91.1 L-240.5 -87.1 L-238.1 -83.5 L-235.4 -80.4 L-232.4 -77.6 L-229.4 -74.9 L-226.3 -72.3 L-223.2 -69.7 L-220.1 -67.1 L-216.8 -64.7 L-213.4 -62.5 L-209.8 -60.7 L-205.9 -59.2 L-201.9 -57.9 L-197.9 -56.5 L-193.9 -55.2 L-189.8 -53.9 L-185.8 -52.6 L-181.8 -51.2 L-177.8 -49.9 L-173.8 -48.6 L-169.8 -47.2 L-165.8 -45.8 L-161.9 -44.4 L-158.0 -42.9 L-154.1 -41.4 L-150.2 -39.9 L-146.3 -38.4 L-142.4 -36.9 L-138.5 -35.4 L-134.6 -33.9 L-130.7 -32.4 L-126.8 -30.9 L-122.9 -29.4 L-119.0 -27.9 L-115.2 -26.4 L-111.5 -24.6 L-108.0 -22.6 L-104.6 -20.4 L-101.3 -18.0 L-98.1 -15.5 L-95.0 -13.0 L-91.8 -10.6 L-88.6 -8.1 L-85.4 -5.6 L-82.3 -3.1 L-79.1 -0.6 L-75.9 1.9 L-72.7 4.4 L-69.5 6.8 L-66.1 9.0 L-62.6 11.1 L-59.0 12.9 L-55.3 14.7 L-51.5 16.4 L-47.7 18.0 L-43.6 19.2 L-39.1 19.8 L-33.8 19.3 L-27.4 17.4 L-19.8 13.7 L-10.5 7.7 L-0.0 0.0 Z" fill="#F4F5F2" stroke="#1C2021" stroke-width="4.52" stroke-linejoin="round"/>
  <path d="M-17.1 -32.6 L-18.7 -33.7 L-20.2 -34.8 L-21.7 -35.9 L-23.3 -37.0 L-24.8 -38.1 L-26.3 -39.2 L-27.8 -40.3 L-29.4 -41.3 L-31.1 -42.2 L-32.7 -43.2 L-34.4 -44.1 L-36.1 -45.0 L-37.7 -45.9 L-39.4 -46.9 L-41.0 -47.8 L-42.7 -48.7 L-44.3 -49.6 L-46.0 -50.6 L-47.6 -51.5 L-49.3 -52.4 L-50.9 -53.4 L-52.6 -54.3 L-54.2 -55.2 L-55.9 -56.1 L-57.5 -57.1 L-59.2 -58.0 L-60.8 -58.9 L-62.5 -59.8 L-64.1 -60.8 L-65.8 -61.7 L-67.4 -62.6 L-69.1 -63.5 L-70.8 -64.5 L-72.4 -65.4 L-74.1 -66.3 L-75.7 -67.3 L-77.4 -68.2 L-78.9 -69.3 L-80.4 -70.4 L-81.9 -71.6 M-54.0 -13.6 L-54.9 -14.2 L-55.8 -14.8 L-56.6 -15.4 L-57.5 -16.0 L-58.4 -16.6 L-59.2 -17.2 L-60.1 -17.8 L-61.0 -18.4 L-61.9 -19.0 L-62.7 -19.6 L-63.6 -20.2 L-64.5 -20.8 L-65.4 -21.4 L-66.2 -22.0 L-67.1 -22.6 L-68.0 -23.2 L-68.9 -23.8 L-69.7 -24.4 L-70.6 -25.0 L-71.5 -25.6 L-72.4 -26.2 L-73.2 -26.8 L-74.1 -27.4 L-75.0 -28.0 L-75.8 -28.6 L-76.7 -29.2 L-77.6 -29.8 L-78.5 -30.4 L-79.3 -31.0 L-80.2 -31.6 L-81.1 -32.2 L-82.0 -32.8 L-82.8 -33.4 L-83.7 -34.0 L-84.6 -34.5 L-85.5 -35.1 L-86.3 -35.7 L-87.2 -36.3 L-88.1 -36.9 L-89.0 -37.5 M-121.8 -104.8 L-123.7 -106.3 L-125.7 -107.9 L-127.6 -109.4 L-129.5 -111.0 L-131.4 -112.6 L-133.3 -114.1 L-135.2 -115.7 L-137.2 -117.3 L-139.1 -118.8 L-141.0 -120.4 L-142.9 -121.9 L-144.8 -123.5 L-146.8 -125.1 L-148.7 -126.6 L-150.6 -128.2 L-152.5 -129.8 L-154.4 -131.3 L-156.4 -132.9 L-158.3 -134.5 L-160.2 -136.0 L-162.4 -137.2 L-164.6 -138.4 L-166.8 -139.6 L-169.0 -140.7 L-171.2 -141.9 L-173.4 -143.1 L-175.6 -144.2 L-177.8 -145.4 L-180.0 -146.6 L-182.2 -147.7 L-184.4 -148.9 L-186.6 -150.1 L-188.8 -151.2 L-191.0 -152.4 L-193.7 -153.0 L-196.3 -153.6 L-198.9 -154.1 L-201.5 -154.7 L-204.2 -155.3 L-206.8 -155.9 M-161.7 -73.4 L-163.5 -74.3 L-165.4 -75.2 L-167.2 -76.1 L-169.0 -77.0 L-170.9 -77.8 L-172.7 -78.7 L-174.5 -79.6 L-176.4 -80.5 L-178.2 -81.3 L-180.0 -82.2 L-181.9 -83.1 L-183.7 -84.0 L-185.5 -84.9 L-187.3 -85.7 L-189.2 -86.6 L-191.0 -87.5 L-192.8 -88.4 L-194.6 -89.3 L-196.2 -90.5 L-197.9 -91.7 L-199.5 -92.8 L-201.1 -94.0 L-202.7 -95.2 L-204.4 -96.3 L-206.0 -97.5 L-207.6 -98.7 L-209.2 -99.8 L-210.9 -101.0 L-212.5 -102.2 L-214.1 -103.3 L-215.7 -104.5 L-217.4 -105.7 L-219.0 -106.8 L-220.6 -108.0 L-222.2 -109.2 L-223.5 -110.8 L-224.8 -112.4 L-226.2 -114.0 L-227.5 -115.6 L-228.8 -117.2" fill="none" stroke="#1C2021" stroke-width="4.52" stroke-linecap="round" stroke-linejoin="round"/>
  <path d="M-86.8 8.8 L-92.8 4.1 L-98.7 -0.5 L-104.7 -5.1 L-111.1 -9.1 L-118.3 -11.9 L-125.6 -14.7 L-132.8 -17.6 L-140.1 -20.4 L-147.3 -23.2 L-154.5 -26.1 L-161.8 -28.9 L-169.1 -31.6 L-176.6 -34.1 L-184.1 -36.6 L-191.5 -39.1 L-199.0 -41.6 L-206.5 -44.1 L-213.7 -47.0 L-219.5 -51.9 L-225.3 -56.7" fill="none" stroke="#1C2021" stroke-width="4.52" stroke-linecap="round"/>
  <path d="M-164.6 -158.2 L-166.5 -161.3 L-168.5 -162.9 L-170.4 -164.0 L-172.4 -164.7 L-174.4 -165.1 L-176.3 -165.1 L-178.3 -164.8 L-180.2 -164.3 L-182.2 -163.4 L-184.2 -162.2 L-186.1 -160.6 L-188.1 -158.8 L-190.0 -156.6 L-192.0 -154.0 L-194.0 -151.1 L-195.9 -147.9 L-197.9 -144.3 L-199.8 -140.4 L-201.8 -136.1 L-203.8 -131.6 L-205.7 -126.7 L-207.7 -121.5 L-209.6 -116.0 L-211.6 -110.2 L-213.6 -104.0 L-215.5 -97.5 L-217.5 -90.5 L-219.4 -81.8" fill="none" stroke="#1C2021" stroke-width="34.38" stroke-linecap="round" stroke-linejoin="round"/>
  <path d="M-164.6 -158.2 L-166.5 -161.3 L-168.5 -162.9 L-170.4 -164.0 L-172.4 -164.7 L-174.4 -165.1 L-176.3 -165.1 L-178.3 -164.8 L-180.2 -164.3 L-182.2 -163.4 L-184.2 -162.2 L-186.1 -160.6 L-188.1 -158.8 L-190.0 -156.6 L-192.0 -154.0 L-194.0 -151.1 L-195.9 -147.9 L-197.9 -144.3 L-199.8 -140.4 L-201.8 -136.1 L-203.8 -131.6 L-205.7 -126.7 L-207.7 -121.5 L-209.6 -116.0 L-211.6 -110.2 L-213.6 -104.0 L-215.5 -97.5 L-217.5 -90.5 L-219.4 -81.8" fill="none" stroke="#F4F5F2" stroke-width="26.24" stroke-linecap="round" stroke-linejoin="round"/>
  <path d="M-20.7 -55.1 L-20.7 -62.1 L-20.7 -69.1 L-20.7 -76.1 L-20.7 -83.1 L-20.7 -90.1 L-20.7 -97.1 L-20.7 -104.1 L-20.7 -111.1 L-20.7 -118.1 L-20.7 -125.1 L-20.7 -132.1 L-20.7 -139.1" fill="none" stroke="#1C2021" stroke-width="34.38" stroke-linecap="round" stroke-linejoin="round"/>
  <path d="M-20.7 -55.1 L-20.7 -62.1 L-20.7 -69.1 L-20.7 -76.1 L-20.7 -83.1 L-20.7 -90.1 L-20.7 -97.1 L-20.7 -104.1 L-20.7 -111.1 L-20.7 -118.1 L-20.7 -125.1 L-20.7 -132.1 L-20.7 -139.1" fill="none" stroke="#F4F5F2" stroke-width="26.24" stroke-linecap="round" stroke-linejoin="round"/>
  <path d="M-63.6 4.7 L-63.6 -2.3 L-63.6 -9.3 L-63.6 -16.3 L-63.6 -23.3 L-63.6 -30.3 L-63.6 -37.3 L-63.6 -44.3 L-63.6 -51.3 L-63.6 -58.3 L-63.6 -65.3 L-63.6 -72.3 L-63.6 -79.3" fill="none" stroke="#1C2021" stroke-width="34.38" stroke-linecap="round" stroke-linejoin="round"/>
  <path d="M-63.6 4.7 L-63.6 -2.3 L-63.6 -9.3 L-63.6 -16.3 L-63.6 -23.3 L-63.6 -30.3 L-63.6 -37.3 L-63.6 -44.3 L-63.6 -51.3 L-63.6 -58.3 L-63.6 -65.3 L-63.6 -72.3 L-63.6 -79.3" fill="none" stroke="#F4F5F2" stroke-width="26.24" stroke-linecap="round" stroke-linejoin="round"/>
  <path d="M-75.2 -131.0 L-81.2 -122.3 L-84.1 -117.0 L-86.1 -112.4 L-87.2 -108.1 L-87.6 -104.1 L-87.3 -100.3 L-86.2 -96.6 L-84.5 -93.0 L-82.0 -89.5 L-78.6 -86.0 L-74.0 -82.3 L-65.5 -76.7 L-56.7 -71.5 L-51.3 -69.0 L-46.6 -67.4 L-42.2 -66.5 L-38.0 -66.4 L-33.9 -66.9 L-30.0 -68.1 L-26.1 -70.0 L-22.3 -72.5 L-18.5 -76.0 L-14.3 -80.6 L-8.0 -89.0 L-2.0 -97.7 L0.9 -103.0 L2.9 -107.6 L4.0 -111.9 L4.4 -115.9 L4.1 -119.7 L3.0 -123.4 L1.3 -127.0 L-1.2 -130.5 L-4.6 -134.0 L-9.2 -137.7 L-17.7 -143.3 L-26.5 -148.5 L-31.9 -151.0 L-36.6 -152.6 L-41.0 -153.5 L-45.2 -153.6 L-49.3 -153.1 L-53.2 -151.9 L-57.1 -150.0 L-60.9 -147.5 L-64.7 -144.0 L-68.9 -139.4 L-75.2 -131.0" fill="none" stroke="#1C2021" stroke-width="34.38" stroke-linecap="round" stroke-linejoin="round"/>
  <path d="M-75.2 -131.0 L-81.2 -122.3 L-84.1 -117.0 L-86.1 -112.4 L-87.2 -108.1 L-87.6 -104.1 L-87.3 -100.3 L-86.2 -96.6 L-84.5 -93.0 L-82.0 -89.5 L-78.6 -86.0 L-74.0 -82.3 L-65.5 -76.7 L-56.7 -71.5 L-51.3 -69.0 L-46.6 -67.4 L-42.2 -66.5 L-38.0 -66.4 L-33.9 -66.9 L-30.0 -68.1 L-26.1 -70.0 L-22.3 -72.5 L-18.5 -76.0 L-14.3 -80.6 L-8.0 -89.0 L-2.0 -97.7 L0.9 -103.0 L2.9 -107.6 L4.0 -111.9 L4.4 -115.9 L4.1 -119.7 L3.0 -123.4 L1.3 -127.0 L-1.2 -130.5 L-4.6 -134.0 L-9.2 -137.7 L-17.7 -143.3 L-26.5 -148.5 L-31.9 -151.0 L-36.6 -152.6 L-41.0 -153.5 L-45.2 -153.6 L-49.3 -153.1 L-53.2 -151.9 L-57.1 -150.0 L-60.9 -147.5 L-64.7 -144.0 L-68.9 -139.4 L-75.2 -131.0" fill="none" stroke="#F4F5F2" stroke-width="26.24" stroke-linecap="round" stroke-linejoin="round"/>
  </g>
</svg>`;

// The same drawing with the colours of tile and figure swapped (one pass, so the swap is simultaneous) and a darker side of the sole.
const SWAP = { '#1C2021': WHITE, [WHITE]: '#1C2021', '#C9CCC4': '#4A5153' };
const lightSvg = svg.replace(/#(1C2021|F4F5F2|C9CCC4)/g, (colour) => SWAP[colour]);

async function render(svg, size) {
  const win = new BrowserWindow({ show: false, width: size, height: size, useContentSize: true, frame: false, transparent: true,
    webPreferences: { offscreen: true, sandbox: true, zoomFactor: 1 } });
  const html = `<html><body style="margin:0;background:transparent;overflow:hidden"><img src="data:image/svg+xml;base64,${Buffer.from(svg).toString('base64')}" style="width:${size}px;height:${size}px;display:block"></body></html>`;
  await win.loadURL('data:text/html;base64,' + Buffer.from(html).toString('base64'));
  await new Promise((r) => setTimeout(r, 300));
  const img = await win.webContents.capturePage({ x: 0, y: 0, width: size, height: size });
  win.destroy();
  const s = img.getSize();
  if (s.width !== size) { // HiDPI capture: scale back to the exact pixel size
    return img.resize({ width: size, height: size, quality: 'best' }).toPNG();
  }
  return img.toPNG();
}

function buildIco(entries) { // entries: [{size, png}]
  const head = Buffer.alloc(6); head.writeUInt16LE(0, 0); head.writeUInt16LE(1, 2); head.writeUInt16LE(entries.length, 4);
  let offset = 6 + 16 * entries.length;
  const dir = []; const data = [];
  for (const { size, png } of entries) {
    const d = Buffer.alloc(16);
    d.writeUInt8(size >= 256 ? 0 : size, 0); d.writeUInt8(size >= 256 ? 0 : size, 1);
    d.writeUInt8(0, 2); d.writeUInt8(0, 3); d.writeUInt16LE(1, 4); d.writeUInt16LE(32, 6);
    d.writeUInt32LE(png.length, 8); d.writeUInt32LE(offset, 12);
    offset += png.length; dir.push(d); data.push(png);
  }
  return Buffer.concat([head, ...dir, ...data]);
}

app.disableHardwareAcceleration();
app.on('window-all-closed', () => {}); // one window after the other
app.whenReady().then(async () => {
  fs.mkdirSync(OUT, { recursive: true });
  fs.writeFileSync(path.join(OUT, 'icon.svg'), svg);
  fs.writeFileSync(path.join(OUT, 'icon-light.svg'), lightSvg);
  const { nativeImage } = require('electron');
  for (const [name, source] of [['icon', svg], ['icon-light', lightSvg]]) {
    const png512 = await render(source, 512);
    if (name === 'icon') fs.writeFileSync(path.join(OUT, 'icon.png'), png512);
    const big = nativeImage.createFromBuffer(png512);
    const entries = [];
    for (const size of [16, 20, 24, 32, 40, 48, 64, 128, 256]) entries.push({ size, png: big.resize({ width: size, height: size, quality: 'best' }).toPNG() });
    fs.writeFileSync(path.join(OUT, name + '.ico'), buildIco(entries));
  }
  console.log('wrote', fs.readdirSync(OUT).join(', '));
  app.quit();
}).catch((e) => { console.error(e); app.exit(1); });
