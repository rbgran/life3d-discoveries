#!/usr/bin/env python3
"""
verify_circuits.py — Standalone zero-dependency (Python 3 stdlib only) exact unbounded
infinite-grid verifier for Multi-Stage 3D Digital Circuits in S3-6/B6,8,11,12.

Verifies all 4 saved circuit artifacts bit-for-bit on an unbounded Python set of (x,y,z)
coordinates (no toroidal wrap, no bounding-box clipping):
  1. nand_to_fanout.json       — 2-stage cascaded NAND -> FANOUT (90-deg O_h roll-matching), 4/4 rows
  2. gun_clocked_nand.json     — Live P=33 single-barrel gun-clocked NAND, 4/4 rows
  3. half_adder_single_lane.json — 3-stage zero-debris single-lane 3D Half-Adder (SUM & CARRY), 4/4 rows
  4. dlatch_shuttle.json       — Zero-debris clocked 1-bit 3D D-Latch (4/4 state transitions + HOLD 0/1)

Usage:
  python3 circuits/verify_circuits.py   (also run automatically by verify.py)
"""
import itertools
import json
import os
import sys
import time
from collections import defaultdict, deque

HERE = os.path.dirname(os.path.abspath(__file__))
S_RULE = frozenset((3, 4, 5, 6))
B_RULE = frozenset((6, 8, 11, 12))


def step_inf(cells):
    cnt = defaultdict(int)
    for x, y, z in cells:
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for dz in (-1, 0, 1):
                    if dx or dy or dz:
                        cnt[(x + dx, y + dy, z + dz)] += 1
    return {c for c, n in cnt.items() if (n in S_RULE if c in cells else n in B_RULE)}


def sim_n(cells, n):
    cur = set(cells)
    mx = len(cur)
    for _ in range(n):
        cur = step_inf(cur)
        if len(cur) > mx:
            mx = len(cur)
    return cur, mx


def norm_pts(pts):
    pts = list(pts)
    mx = min(x for x, y, z in pts)
    my = min(y for x, y, z in pts)
    mz = min(z for x, y, z in pts)
    return frozenset((x - mx, y - my, z - mz) for x, y, z in pts), (mx, my, mz)


def bbox_of(pts):
    xs = [x for x, y, z in pts]
    ys = [y for x, y, z in pts]
    zs = [z for x, y, z in pts]
    return [max(xs) - min(xs) + 1, max(ys) - min(ys) + 1, max(zs) - min(zs) + 1]


def comps_26(cells, dist=2):
    cells = set(cells)
    comps = []
    while cells:
        s = next(iter(cells))
        q = deque([s])
        cells.remove(s)
        comp = {s}
        while q:
            x, y, z = q.popleft()
            for dx in range(-dist, dist + 1):
                for dy in range(-dist, dist + 1):
                    for dz in range(-dist, dist + 1):
                        nb = (x + dx, y + dy, z + dz)
                        if nb in cells:
                            cells.remove(nb)
                            comp.add(nb)
                            q.append(nb)
        comps.append(comp)
    return comps


# Build exact c/5 ship lookup table across all 12 (dir, roll) x 5 phases = 60 shapes
SHIP_P0 = frozenset({
    (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3),
    (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3),
    (1, 0, 1), (1, 0, 2), (1, 1, 1), (1, 1, 2),
})
SHIP_DB = {}
_seen = {}
for perm in itertools.permutations((0, 1, 2)):
    for signs in itertools.product((-1, 1), repeat=3):
        p0 = {(signs[0] * p[perm[0]], signs[1] * p[perm[1]], signs[2] * p[perm[2]]) for p in SHIP_P0}
        p5, _ = sim_n(p0, 5)
        n0, o0 = norm_pts(p0)
        n5, o5 = norm_pts(p5)
        assert n0 == n5
        vel = (o5[0] - o0[0], o5[1] - o0[1], o5[2] - o0[2])
        if n0 not in _seen:
            bb = bbox_of(n0)
            perp = [i for i in range(3) if vel[i] == 0]
            roll = 0 if bb[perp[1]] == 4 else 1
            _seen[n0] = (vel, roll)
            cur = set(n0)
            for ph in range(5):
                np, op = norm_pts(cur)
                SHIP_DB[np] = (vel, roll, ph, op)
                cur = step_inf(cur)


def identify_ship(cells):
    if len(cells) not in (12, 16):
        return None
    np, op = norm_pts(cells)
    info = SHIP_DB.get(np)
    if info is None:
        return None
    vel, roll, ph, rel_op = info
    p0_org = (op[0] - rel_op[0], op[1] - rel_op[1], op[2] - rel_op[2])
    return (vel, roll, ph, p0_org)


def classify_all(cells, known_statics):
    rem = set(cells)
    statics_ok = known_statics.issubset(rem)
    if statics_ok:
        rem = rem - known_statics
    ships = []
    debris = []
    for c in comps_26(rem, dist=2):
        inf = identify_ship(c)
        if inf is not None:
            ships.append(inf)
        else:
            debris.append((len(c), min(c)))
    return sorted(ships), debris, statics_ok


def pts(d, k):
    return {tuple(p) for p in d[k]}


def verify_all():
    t0 = time.time()
    summary = {"rule": "S3-6/B6,8,11,12", "circuits": {}}
    all_pass = True

    # =========================================================================
    # 1. NAND -> FANOUT (2-stage cascaded logic chain, 90-deg O_h roll-matching)
    # =========================================================================
    print("=== 1. Verifying 2-Stage Cascaded NAND -> FANOUT ===")
    d1 = json.load(open(os.path.join(HERE, "nand_to_fanout.json")))
    stat1 = pts(d1, "eater_nand_A") | pts(d1, "eater_nand_B") | pts(d1, "eater_fanout_plus_x") | pts(d1, "eater_fanout_minus_x")
    full1 = stat1 | pts(d1, "A") | pts(d1, "B") | pts(d1, "CLK_NAND") | pts(d1, "CLK_FANOUT")
    T1 = d1["T"]
    rows1 = {}
    ok1 = True
    for a in (0, 1):
        for b in (0, 1):
            init = stat1 | pts(d1, "CLK_NAND") | pts(d1, "CLK_FANOUT") | (pts(d1, "A") if a else set()) | (pts(d1, "B") if b else set())
            cur, mx = sim_n(init, T1)
            ships, debris, sok = classify_all(cur, stat1)
            exp_n = 0 if (a and b) else 2
            exp_dirs = [] if (a and b) else [(0, -1, 0), (0, 1, 0)]
            ok = sok and len(debris) == 0 and len(ships) == exp_n and sorted(s[0] for s in ships) == exp_dirs
            ok1 &= ok
            rows1[f"{a}{b}"] = {
                "init_pop": len(init), "final_pop": len(cur), "max_pop": mx,
                "output_ships": [{"dir": list(s[0]), "roll": s[1], "phase": s[2], "pos": list(s[3])} for s in ships],
                "debris": len(debris), "statics_intact": sok, "pass": ok,
            }
            print(f"  ({a},{b}): ships={len(ships)} dirs={[s[0] for s in ships]} debris={len(debris)} maxpop={mx} {'PASS' if ok else 'FAIL'}")
    summary["circuits"]["nand_to_fanout"] = {
        "name": d1["name"], "static_cells": len(stat1), "max_init_cells": len(full1),
        "bbox_full_t0": bbox_of(full1), "T": T1, "all_pass": ok1, "rows": rows1,
    }
    all_pass &= ok1

    # =========================================================================
    # 2. Live Gun-Clocked 4/4 NAND
    # =========================================================================
    print("\n=== 2. Verifying Live Gun-Clocked 4/4 3D NAND ===")
    d2 = json.load(open(os.path.join(HERE, "gun_clocked_nand.json")))
    gun2 = pts(d2, "gun")
    stat2 = pts(d2, "eater_A") | pts(d2, "eater_B")
    full2 = gun2 | stat2 | pts(d2, "A") | pts(d2, "B")
    T2 = d2["T"]
    xcut = d2["gun_x_cut"]
    pure_gun_end, _ = sim_n(gun2, T2)
    pure_gun_body = {(x, y, z) for x, y, z in pure_gun_end if x <= xcut}
    pure_ships, pure_deb, _ = classify_all({(x, y, z) for x, y, z in pure_gun_end if x > xcut}, set())
    assert len(pure_deb) == 0
    pure_n = len(pure_ships)
    rows2 = {}
    ok2 = True
    for a in (0, 1):
        for b in (0, 1):
            init = gun2 | stat2 | (pts(d2, "A") if a else set()) | (pts(d2, "B") if b else set())
            cur, mx = sim_n(init, T2)
            gbody = {(x, y, z) for x, y, z in cur if x <= xcut}
            rest = {(x, y, z) for x, y, z in cur if x > xcut}
            ships, debris, sok = classify_all(rest, stat2)
            exp_n = pure_n - (1 if (a and b) else 0)
            ok = (gbody == pure_gun_body) and sok and len(debris) == 0 and len(ships) == exp_n and all(s[0] == (1, 0, 0) for s in ships)
            ok2 &= ok
            rows2[f"{a}{b}"] = {
                "init_pop": len(init), "final_pop": len(cur), "max_pop": mx,
                "gun_body_exact": (gbody == pure_gun_body), "pos_x_ships": len(ships),
                "expected_ships": exp_n, "debris": len(debris), "statics_intact": sok, "pass": ok,
            }
            print(f"  ({a},{b}): gun_exact={gbody==pure_gun_body} +x_ships={len(ships)} (exp {exp_n}) debris={len(debris)} maxpop={mx} {'PASS' if ok else 'FAIL'}")
    summary["circuits"]["gun_clocked_nand"] = {
        "name": d2["name"], "gun_cells": len(gun2), "static_eater_cells": len(stat2),
        "max_init_cells": len(full2), "bbox_full_t0": bbox_of(full2), "T": T2, "all_pass": ok2, "rows": rows2,
    }
    all_pass &= ok2

    # =========================================================================
    # 3. Zero-Debris Single-Lane 3D Half-Adder (SUM = A XOR B, CARRY = A AND B)
    # =========================================================================
    print("\n=== 3. Verifying Zero-Debris Single-Lane 3D Half-Adder ===")
    d3 = json.load(open(os.path.join(HERE, "half_adder_single_lane.json")))
    stat3 = pts(d3, "eater_notQ") | pts(d3, "eater_notP")
    clks3 = pts(d3, "CLK_Q") | pts(d3, "CLK_P") | pts(d3, "CLK_SUM")
    full3 = stat3 | clks3 | pts(d3, "A") | pts(d3, "B")
    T3 = d3["T"]
    rows3 = {}
    sum_sigs = set()
    ok3 = True
    for a in (0, 1):
        for b in (0, 1):
            init = stat3 | clks3 | (pts(d3, "A") if a else set()) | (pts(d3, "B") if b else set())
            cur, mx = sim_n(init, T3)
            ships, debris, sok = classify_all(cur, stat3)
            exp_sum = a ^ b
            exp_carry = a & b
            s_ships = [s for s in ships if s[0] == (1, 0, 0)]
            c_ships = [s for s in ships if s[0] == (0, 0, -1)]
            ok = sok and len(debris) == 0 and len(ships) == exp_sum + exp_carry and len(s_ships) == exp_sum and len(c_ships) == exp_carry
            if s_ships:
                sum_sigs.add(s_ships[0])
            ok3 &= ok
            rows3[f"{a}{b}"] = {
                "init_pop": len(init), "final_pop": len(cur), "max_pop": mx,
                "sum_ships": [{"dir": list(s[0]), "roll": s[1], "phase": s[2], "pos": list(s[3])} for s in s_ships],
                "carry_ships": [{"dir": list(s[0]), "roll": s[1], "phase": s[2], "pos": list(s[3])} for s in c_ships],
                "debris": len(debris), "statics_intact": sok, "pass": ok,
            }
            print(f"  ({a},{b}): SUM={len(s_ships)} (exp {exp_sum}) CARRY={len(c_ships)} (exp {exp_carry}) debris={len(debris)} maxpop={mx} {'PASS' if ok else 'FAIL'}")
    single_lane_sum = (len(sum_sigs) == 1)
    ok3 &= single_lane_sum
    print(f"  Exact single-lane SUM (identical dir, roll, phase, position for 01 & 10): {single_lane_sum}")
    summary["circuits"]["half_adder_single_lane"] = {
        "name": d3["name"], "static_cells": len(stat3), "max_init_cells": len(full3),
        "bbox_full_t0": bbox_of(full3), "T": T3, "single_lane_sum_exact": single_lane_sum,
        "all_pass": ok3, "rows": rows3,
    }
    all_pass &= ok3

    # =========================================================================
    # 4. Zero-Debris Clocked 1-Bit 3D D-Latch (4/4 state transitions + HOLD 0/1)
    # =========================================================================
    print("\n=== 4. Verifying Zero-Debris Clocked 1-Bit 3D D-Latch ===")
    d4 = json.load(open(os.path.join(HERE, "dlatch_shuttle.json")))
    cav0 = pts(d4, "cavity_state0")
    cav1 = pts(d4, "cavity_state1_x4")
    er4 = pts(d4, "eater_reset")
    ew4 = pts(d4, "eater_wset")
    stat4 = cav0 | er4 | ew4
    full4 = cav1 | er4 | ew4 | pts(d4, "W_RESET") | pts(d4, "W_SET") | pts(d4, "DATA")
    T4 = d4["T_check"]
    P_mem = d4["P_mem"]
    rows4 = {}
    ok4 = True
    for q in (0, 1):
        for d in (0, 1):
            base = (cav1 if q == 1 else cav0) | er4 | ew4
            init = base | pts(d4, "W_RESET") | pts(d4, "W_SET") | (pts(d4, "DATA") if d == 1 else set())
            cur, mx = sim_n(init, T4)
            if d == 0:
                ok = (cur == stat4) and (step_inf(cur) == cur)
                rows4[f"Q{q}_D{d}"] = {
                    "transition": f"{q}->{d}", "init_pop": len(init), "final_pop": len(cur),
                    "max_pop": mx, "exact_state0_still_life": ok, "debris": 0 if ok else -1, "pass": ok,
                }
                print(f"  Write (Q={q}, D=0) -> Q'=0: exact_static_40={ok} maxpop={mx} {'PASS' if ok else 'FAIL'}")
            else:
                cur2, mx2 = sim_n(cur, P_mem)
                cur3, mx3 = sim_n(cur2, P_mem)
                rem = cur - stat4
                ok = stat4.issubset(cur) and len(rem) == 12 and (cur == cur2 == cur3)
                rows4[f"Q{q}_D{d}"] = {
                    "transition": f"{q}->{d}", "init_pop": len(init), "final_pop": len(cur),
                    "max_pop": max(mx, mx2, mx3), "exact_P124_periodic_2periods": ok,
                    "debris": 0 if ok else -1, "pass": ok,
                }
                print(f"  Write (Q={q}, D=1) -> Q'=1: exact_P124_periodic={ok} maxpop={max(mx,mx2,mx3)} {'PASS' if ok else 'FAIL'}")
            ok4 &= ok
    hold0_ok = (step_inf(stat4) == stat4)
    h1_end, _ = sim_n(cav1 | er4 | ew4, P_mem)
    hold1_ok = (h1_end == (cav1 | er4 | ew4))
    ok4 &= hold0_ok and hold1_ok
    print(f"  HOLD-0 exact still life: {hold0_ok} | HOLD-1 exact P=124 periodic: {hold1_ok}")
    summary["circuits"]["dlatch_shuttle"] = {
        "name": d4["name"], "static_cells": len(stat4), "max_init_cells": len(full4),
        "bbox_full_t0": bbox_of(full4), "T_write": T4, "P_mem": P_mem,
        "hold0_pass": hold0_ok, "hold1_pass": hold1_ok, "all_pass": ok4, "rows": rows4,
    }
    all_pass &= ok4

    summary["all_pass"] = all_pass
    summary["elapsed_sec"] = round(time.time() - t0, 2)
    print(f"\n{'='*60}\nOVERALL: {'ALL 4 CIRCUITS PASS (16/16 ROWS + HOLD 0/1, 0 DEBRIS)' if all_pass else 'SOME FAIL'} in {summary['elapsed_sec']}s\n{'='*60}")
    sys.exit(0 if all_pass else 1)


if __name__ == "__main__":
    verify_all()
