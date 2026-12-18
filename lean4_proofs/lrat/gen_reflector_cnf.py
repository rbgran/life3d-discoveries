#!/usr/bin/env python3
"""Regenerate the CNF of the CaDiCaL minimality proof for the 16-cell 180-degree reflector.

Faithfully reproduces `sat_minimize_still_life` from
the original search script (target4_minimize_reflector_and_gun.py),
(still-life completion of the touched 'core' cells of one symmetric half, inside a padded box,
with the reaction envelope / approach corridor forced dead), plus the cardinality bound
`pop <= K` encoded with PySAT CardEnc.atmost (sequential counter), exactly as in that script.

Usage: gen_reflector_cnf.py HALF PAD K OUT.cnf [--dump-json meta.json]
  HALF in {bot, top}
"""
import json, os, sys
from collections import defaultdict, deque
from pysat.card import CardEnc, EncType

S = {3, 4, 5, 6}
B = {6, 8, 11, 12}

def step_inf(cells):
    cnt = defaultdict(int)
    for x, y, z in cells:
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for dz in (-1, 0, 1):
                    if dx or dy or dz:
                        cnt[(x + dx, y + dy, z + dz)] += 1
    return {c for c, n in cnt.items() if (n in S if c in cells else n in B)}

def build(half, pad, K):
    rinfo = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "reflector_input_30cell.json")))
    stator0 = set(tuple(p) for p in rinfo["stator"])
    p0 = set(tuple(p) for p in rinfo["p0"])
    ship_start = {(x - 3, y, z) for x, y, z in p0}
    prev = stator0 | ship_start
    changed_ever = set()
    for t in range(1, 75):
        nxt = step_inf(prev)
        changed_ever |= (nxt ^ prev)
        prev = nxt
    nbhd_changed = set()
    for x, y, z in changed_ever:
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for dz in (-1, 0, 1):
                    nbhd_changed.add((x + dx, y + dy, z + dz))
    must_alive = stator0 & nbhd_changed
    must_dead = nbhd_changed - stator0
    for x in range(-5, 6):
        for y in range(4, 10):
            for z in range(3, 11):
                if (x, y, z) not in must_alive:
                    must_dead.add((x, y, z))
    if half == "bot":
        req_alive = {p for p in must_alive if p[1] <= 6}
        forb_dead = must_dead | {(x, y, z) for x in range(0, 14) for y in range(6, 15) for z in range(0, 14)}
    else:
        req_alive = {p for p in must_alive if p[1] >= 7}
        forb_dead = must_dead | {(x, y, z) for x in range(0, 14) for y in range(0, 8) for z in range(0, 14)}

    xs = [x for x, y, z in req_alive]; ys = [y for x, y, z in req_alive]; zs = [z for x, y, z in req_alive]
    x0, x1 = min(xs) - pad, max(xs) + pad
    y0, y1 = min(ys) - pad, max(ys) + pad
    z0, z1 = min(zs) - pad, max(zs) + pad
    var_of, free_cells, nxt_v = {}, [], 1
    for x in range(x0, x1 + 1):
        for y in range(y0, y1 + 1):
            for z in range(z0, z1 + 1):
                c = (x, y, z)
                if c in req_alive or c in forb_dead:
                    continue
                var_of[c] = nxt_v; free_cells.append(c); nxt_v += 1
    clauses = []

    def add_sl(c, is_alive_fixed, is_dead_fixed):
        nonlocal nxt_v
        c_var = var_of.get(c, None)
        fixed_alive, nb_vars = 0, []
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for dz in (-1, 0, 1):
                    if not (dx or dy or dz):
                        continue
                    nb = (c[0] + dx, c[1] + dy, c[2] + dz)
                    if nb in req_alive:
                        fixed_alive += 1
                    elif nb in var_of:
                        nb_vars.append(var_of[nb])
        n_free = len(nb_vars)
        if n_free == 0:
            if is_alive_fixed and fixed_alive not in S: clauses.append([])
            if is_dead_fixed and fixed_alive in B: clauses.append([])
            return
        max_k = min(n_free, 13 - fixed_alive)
        if max_k <= 0:
            if is_alive_fixed and fixed_alive not in S: clauses.append([])
            if is_dead_fixed and fixed_alive in B: clauses.append([])
            return
        cur = {}
        for idx, v in enumerate(nb_vars, 1):
            lim = min(idx, max_k)
            nxt = {}
            for k in range(1, lim + 1):
                sv = nxt_v; nxt_v += 1; nxt[k] = sv
                if k == 1:
                    if 1 in cur:
                        clauses.append([-cur[1], sv]); clauses.append([-v, sv]); clauses.append([-sv, cur[1], v])
                    else:
                        clauses.append([-v, sv]); clauses.append([-sv, v])
                else:
                    if k in cur:
                        clauses.append([-cur[k], sv]); clauses.append([-v, -cur[k - 1], sv])
                        clauses.append([-sv, cur[k], v]); clauses.append([-sv, cur[k], cur[k - 1]])
                    else:
                        clauses.append([-v, -cur[k - 1], sv]); clauses.append([-sv, v]); clauses.append([-sv, cur[k - 1]])
            cur = nxt

        def forbid_exact(T, cond):
            need = T - fixed_alive
            if need < 0 or need > n_free: return
            lits = list(cond)
            if need > 0:
                if need not in cur: return
                lits.append(-cur[need])
            if need + 1 <= max_k and (need + 1) in cur:
                lits.append(cur[need + 1])
            clauses.append(lits)

        if is_alive_fixed:
            if 3 - fixed_alive > 0:
                clauses.append([cur[3 - fixed_alive]] if (3 - fixed_alive) in cur else [])
            if 7 - fixed_alive <= max_k and (7 - fixed_alive) in cur:
                clauses.append([-cur[7 - fixed_alive]])
        elif is_dead_fixed:
            for bval in B: forbid_exact(bval, [])
        else:
            if 3 - fixed_alive > 0:
                clauses.append([-c_var, cur[3 - fixed_alive]] if (3 - fixed_alive) in cur else [-c_var])
            if 7 - fixed_alive <= max_k and (7 - fixed_alive) in cur:
                clauses.append([-c_var, -cur[7 - fixed_alive]])
            for bval in B: forbid_exact(bval, [c_var])

    for x in range(x0 - 1, x1 + 2):
        for y in range(y0 - 1, y1 + 2):
            for z in range(z0 - 1, z1 + 2):
                c = (x, y, z)
                if c in req_alive: add_sl(c, True, False)
                elif c in var_of: add_sl(c, False, False)
                else:
                    if any((x + dx, y + dy, z + dz) in req_alive or (x + dx, y + dy, z + dz) in var_of
                           for dx in (-1, 0, 1) for dy in (-1, 0, 1) for dz in (-1, 0, 1) if dx or dy or dz):
                        add_sl(c, False, True)
    base_nv = nxt_v - 1
    free_vars = [var_of[c] for c in free_cells]
    bound_free = K - len(req_alive)
    card = []
    if bound_free < 0:
        card = [[]]
    elif bound_free < len(free_vars):
        cnf = CardEnc.atmost(lits=free_vars, bound=bound_free, top_id=nxt_v, encoding=EncType.seqcounter)
        card = cnf.clauses
        nxt_v = cnf.nv + 1
    meta = dict(half=half, pad=pad, K=K, box=[x0, x1, y0, y1, z0, z1],
                req_alive=sorted(req_alive), n_free=len(free_vars), bound_free=bound_free,
                cell_vars={str(c): v for c, v in var_of.items()},
                n_base_clauses=len(clauses), n_card_clauses=len(card))
    return clauses + card, nxt_v - 1, meta

if __name__ == "__main__":
    half, pad, K, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    cls, nv, meta = build(half, pad, K)
    with open(out, "w") as f:
        f.write(f"c 3D Life S3-6/B6,8,11,12: still-life completion of the {half} half of the 30-cell reflector core\n")
        f.write(f"c pad={pad}, total population of the half <= {K} (required core cells: {len(meta['req_alive'])})\n")
        f.write(f"p cnf {nv} {len(cls)}\n")
        for cl in cls:
            f.write(" ".join(map(str, cl)) + " 0\n")
    if "--dump-json" in sys.argv:
        json.dump(meta, open(sys.argv[sys.argv.index("--dump-json") + 1], "w"), indent=1)
    print(json.dumps({k: meta[k] for k in meta if k != "cell_vars"}), "vars", nv, "clauses", len(cls))
