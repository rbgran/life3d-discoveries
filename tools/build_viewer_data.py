#!/usr/bin/env python3
"""Regenerate viewer/patterns.js from patterns/*.json (stdlib only)."""
import json, glob, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
pats = []
for f in sorted(glob.glob(os.path.join(ROOT, "patterns", "*.json"))):
    p = json.load(open(f))
    pats.append({"id": p["id"], "name": p["name"], "rule": p["rule"], "cells": p["cells"],
                 "description": p.get("description", ""), "kind": p.get("kind", ""),
                 "period": p.get("period"),
                 "object_cell_count": p.get("object_cell_count", p["cell_count"])})
out = os.path.join(ROOT, "viewer", "patterns.js")
with open(out, "w") as fh:
    fh.write("// Generated from ../patterns/*.json by tools/build_viewer_data.py\n")
    fh.write("window.LIFE3D_PATTERNS = " + json.dumps(pats, separators=(",", ":")) + ";\n")
print(f"wrote {out} ({len(pats)} patterns)")
