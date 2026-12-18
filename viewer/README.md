# Interactive 3D viewer

Open `viewer/index.html` through a local web server (browsers block ES-module imports over `file://`):

```bash
python3 -m http.server 8000      # from the repository root
# then visit http://localhost:8000/viewer/
```

Pick any of the 34 patterns, then Play / Step / Reset, adjust speed, or isolate a z-slice.
Drag to rotate, scroll to zoom, right-drag to pan. Append `#<pattern_id>` to the URL to open a pattern directly.

`patterns.js` is generated from `../patterns/*.json` by `tools/build_viewer_data.py`.
Three.js r160 and OrbitControls are vendored in `vendor/` (MIT license, see `vendor/LICENSE-three.txt`).
