#!/usr/bin/env python3
"""verify.py - exact, unbounded, infinite sparse-grid verification of every pattern in patterns/.

Zero dependencies: Python 3 standard library only.

    python3 verify.py            # verify everything, print the PASS/FAIL table
    python3 verify.py --bench    # also re-run the seeded random-soup benchmark (to t = 150..200)

The engine stores live cells as a Python set of (x, y, z) integer tuples, so the grid is
truly infinite (no bounding box, no wrap-around, no hash collisions).
Exit status is 0 only if every check passes.
"""
import glob
import json
import os
import random
import sys
from collections import defaultdict, deque

HERE = os.path.dirname(os.path.abspath(__file__))
PATTERNS = os.path.join(HERE, "patterns")

NB = [(a, b, c) for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1) if (a, b, c) != (0, 0, 0)]
_RULES = {}


def parse_rule(rule):
    if rule in _RULES:
        return _RULES[rule]
    s = rule.replace("\u2013", "-").replace(" ", "").upper()
    sp, bp = s.split("/")

    def expand(part):
        out = set()
        for tok in part[1:].split(","):
            if "-" in tok:
                a, b = tok.split("-")
                out.update(range(int(a), int(b) + 1))
            elif tok:
                out.add(int(tok))
        return frozenset(out)

    _RULES[rule] = (expand(sp), expand(bp))
    return _RULES[rule]


def step(cells, rule):
    S, B = parse_rule(rule)
    cnt = defaultdict(int)
    for x, y, z in cells:
        for a, b, c in NB:
            cnt[(x + a, y + b, z + c)] += 1
    return {p for p, n in cnt.items() if (n in S if p in cells else n in B)}


def run(cells, rule, ticks):
    cur = set(cells)
    for _ in range(ticks):
        cur = step(cur, rule)
    return cur


def bbox(cells):
    return tuple(max(c[i] for c in cells) - min(c[i] for c in cells) + 1 for i in range(3))


def mins(cells):
    return tuple(min(c[i] for c in cells) for i in range(3))


def normalize(cells):
    m = mins(cells)
    return frozenset((x - m[0], y - m[1], z - m[2]) for x, y, z in cells), m


def components(cells, dist=2):
    """Connected components; dist=2 joins cells that can interact within one tick."""
    cells = set(cells)
    out = []
    rng = range(-dist, dist + 1)
    while cells:
        s = cells.pop()
        q = deque([s])
        comp = {s}
        while q:
            x, y, z = q.popleft()
            for a in rng:
                for b in rng:
                    for c in rng:
                        n = (x + a, y + b, z + c)
                        if n in cells:
                            cells.remove(n)
                            comp.add(n)
                            q.append(n)
        out.append(comp)
    return out


def classify(comp, rule, max_p=12):
    """Return ('ship'|'osc'|'still', period, displacement, pop) or ('active', ...)."""
    cur = set(comp)
    n0, o0 = normalize(cur)
    for t in range(1, max_p + 1):
        cur = step(cur, rule)
        if not cur or len(cur) > 400:
            return ("active", 0, (0, 0, 0), len(comp))
        nt, ot = normalize(cur)
        if nt == n0:
            v = tuple(ot[i] - o0[i] for i in range(3))
            if v != (0, 0, 0):
                return ("ship", t, v, len(comp))
            return ("osc" if t > 1 else "still", t, (0, 0, 0), len(comp))
    return ("active", 0, (0, 0, 0), len(comp))


def axis_dir(v):
    names = {(1, 0, 0): "+x", (-1, 0, 0): "-x", (0, 1, 0): "+y", (0, -1, 0): "-y", (0, 0, 1): "+z", (0, 0, -1): "-z"}
    for k, n in names.items():
        if all(v[i] * (abs(k[i])) == k[i] and (k[i] != 0 or v[i] == 0) for i in range(3)):
            return n
    return str(tuple(v))


# ----------------------------------------------------------------------------- checks

def check_gun(p):
    v = p["verification"]
    rule, P, nper = p["rule"], v["period"], v["periods"]
    init = {tuple(c) for c in p["cells"]}
    zlo = min(c[2] for c in init)
    zhi = max(c[2] for c in init)

    def core(s):
        return frozenset(c for c in s if zlo - 1 <= c[2] <= zhi + 1)

    states = [set(init)]
    cur = set(init)
    horizon = nper * P + 2 * P + 5
    for _ in range(horizon):
        cur = step(cur, rule)
        states.append(set(cur))
    # the gun core (everything between the barrels) must be periodic with period P.
    # The stored phase may be a predecessor of the cycle (the 84-cell guns are stored one tick
    # before their cycle), so allow a start-up of at most 2 ticks.
    t0 = None
    for t in range(0, 3):
        if all(core(states[t + k * P]) == core(states[t]) for k in range(1, nper + 1)):
            t0 = t
            break
    core_ok = t0 is not None
    # P must be the fundamental period (no smaller repeat)
    fundamental = core_ok and not any(core(states[t0 + q]) == core(states[t0]) for q in range(1, P))
    end_t = nper * P
    end = states[end_t]
    outside = [c for c in components(end) if min(q[2] for q in c) < zlo - 1 or max(q[2] for q in c) > zhi + 1]
    cls = [classify(c, rule) for c in outside]
    pz = [k for k in cls if k[0] == "ship" and k[1] == 5 and axis_dir(k[2]) == "+z"]
    nz = [k for k in cls if k[0] == "ship" and k[1] == 5 and axis_dir(k[2]) == "-z"]
    debris = len(cls) - len(pz) - len(nz)
    want = set(v["streams"])
    stream_ok = (("+z" in want) == (len(pz) > 0)) and (("-z" in want) == (len(nz) > 0))
    spp = v.get("ships_per_period", len(v["streams"]))
    per_barrel = spp // len(v["streams"])
    # ships emitted during start-up may still sit inside the core window, so allow a shortfall of <= 2 per barrel
    per_stream_ok = all(per_barrel * nper - 2 <= n <= per_barrel * nper + 1
                        for n, s in ((len(pz), "+z"), (len(nz), "-z")) if s in want)
    ok = core_ok and fundamental and debris == 0 and stream_ok and per_stream_ok
    detail = (f"core periodic with period {P} for {nper} periods (from t={t0}): {core_ok}; fundamental: {fundamental}; "
              f"t={end_t}: {len(pz)} +z and {len(nz)} -z c/5 ships, debris components {debris}")
    return ok, detail


def check_eventual_oscillator(p):
    v = p["verification"]
    rule, P = p["rule"], v["period"]
    init = {tuple(c) for c in p["cells"]}
    bb0 = bbox(init)
    states = [set(init)]
    cur = set(init)
    total = v["max_transient"] + v["cycles"] * P
    maxbb = bb0
    for _ in range(total):
        cur = step(cur, rule)
        states.append(set(cur))
        b = bbox(cur)
        maxbb = tuple(max(maxbb[i], b[i]) for i in range(3))
    t0 = None
    for t in range(0, v["max_transient"] + 1):
        if states[t] == states[t + P]:
            t0 = t
            break
    if t0 is None:
        return False, f"no t <= {v['max_transient']} with state(t+{P}) == state(t)"
    cycles_ok = all(states[t0 + k * P] == states[t0] for k in range(1, v["cycles"] + 1))
    fundamental = not any(states[t0 + q] == states[t0] for q in range(1, P))
    bounded = maxbb == bb0 or all(maxbb[i] <= bb0[i] + 0 for i in range(3))
    ok = cycles_ok and fundamental and bounded
    return ok, (f"state(t+{P}) == state(t) from t={t0} (checked {v['cycles']} cycles to t={t0 + v['cycles'] * P}): "
                f"{cycles_ok}; fundamental: {fundamental}; bounded, bbox stays {maxbb[0]}x{maxbb[1]}x{maxbb[2]}: {bounded}")


def check_oscillator(p):
    v = p["verification"]
    rule, P = p["rule"], v["period"]
    init = {tuple(c) for c in p["cells"]}
    cur = set(init)
    first = None
    for t in range(1, v["cycles"] * P + 1):
        cur = step(cur, rule)
        if cur == init:
            first = t
            break
    ok = first == P
    ncomp = len(components(init, 1))
    return ok, f"returns exactly to t=0 first at t={first} (expected {P}); 6-connected components: {ncomp}"


def check_spaceship(p):
    v = p["verification"]
    rule, P = p["rule"], v["period"]
    init = {tuple(c) for c in p["cells"]}
    n0, o0 = normalize(init)
    cur = set(init)
    returns = []
    pops = []
    for t in range(1, v["periods"] * P + 1):
        cur = step(cur, rule)
        pops.append(len(cur))
        nt, ot = normalize(cur)
        if nt == n0:
            returns.append((t, tuple(ot[i] - o0[i] for i in range(3))))
    if not returns:
        return False, "never returns to its own shape"
    first_t, disp = returns[0]
    moved = disp != (0, 0, 0)
    consistent = all(t == k * first_t and d == tuple(k * disp[i] for i in range(3)) for k, (t, d) in enumerate(returns, 1))
    ok = first_t == P and moved and consistent and len(returns) == v["periods"]
    if v.get("displacement") is not None:
        ok = ok and tuple(v["displacement"]) == disp
    if v.get("speed_cells") is not None:
        ok = ok and sum(abs(d) for d in disp) == v["speed_cells"]
    phases = sorted(set([len(init)] + pops[:P - 1]))
    return ok, (f"period {first_t}, displacement {disp} ({axis_dir(disp) if any(disp) else '-'}), "
                f"{len(returns)} periods checked; populations over cycle {phases}")


def check_reflector(p):
    v = p["verification"]
    rule = p["rule"]
    cat = {tuple(c) for c in p["verification"]["parts"]["catalyst"]}
    ship = {tuple(c) for c in p["verification"]["parts"]["incoming_ship"]}
    shots, gap = v["shots"], v["shot_spacing"]
    still = step(cat, rule) == cat
    ship_cls = classify(ship, rule)
    cur = set(cat) | set(ship)
    for s in range(shots):
        for _ in range(gap):
            cur = step(cur, rule)
        if s < shots - 1:
            if cur & ship:
                return False, f"shot {s + 2} overlaps existing cells"
            cur |= ship
    # let the last reflection finish and the outputs separate
    for _ in range(600):
        cur = step(cur, rule)
        rem = cur - cat
        if cat <= cur and rem and max(c[0] for c in rem) < min(c[0] for c in ship) - 3 and \
                all(classify(c, rule)[0] == "ship" for c in components(rem)) and len(components(rem)) == shots:
            break
    intact = cat <= cur
    rem = cur - cat
    comps = components(rem)
    cls = [classify(c, rule) for c in comps]
    good = [k for k in cls if k[0] == "ship" and k[1] == v["out_period"] and tuple(k[2]) == tuple(v["out_velocity"])]
    lane_ok = True
    lane_txt = ""
    if v.get("lane_offset") is not None:
        offs = []
        for c in comps:
            s = set(c)
            for _ in range(v["out_period"]):
                if sorted(bbox(s)) == [2, 2, 4]:
                    break
                s = step(s, rule)
            offs.append((min(q[1] for q in s) - min(q[1] for q in ship), min(q[2] for q in s) - min(q[2] for q in ship)))
        lane_ok = all(list(o) == list(v["lane_offset"]) for o in offs)
        lane_txt = f"; lane offsets (dy,dz) {sorted(set(offs))}"
    far_ok, finfo = far_approach(cat, ship, rule)
    ok = still and ship_cls[0] == "ship" and intact and len(comps) == shots and len(good) == shots and cur - cat == rem and lane_ok and far_ok
    far_txt = (f"; far approach from {finfo['k']} periods upstream (Chebyshev distance {finfo['gap']}) reaches the stored t=0 state with zero premature interaction: {far_ok}"
               if "error" not in finfo else "; far approach: incoming_ship is not a spaceship")
    return ok, (f"catalyst is a still life: {still}; {shots} consecutive shot(s) {gap} ticks apart -> "
                f"{len(good)} returning c/{v['out_period']} ship(s) heading {axis_dir(v['out_velocity'])}, "
                f"catalyst intact: {intact}, other components: {len(comps) - len(good)}{lane_txt}{far_txt}")


def check_eater(p):
    v = p["verification"]
    rule = p["rule"]
    cat = {tuple(c) for c in v["parts"]["catalyst"]}
    still = step(cat, rule) == cat
    # single-shot recovery for every ship phase
    from_phases = []
    base_ship = {tuple(c) for c in v["parts"]["incoming_ship"]}
    phases = [base_ship]
    for _ in range(4):
        phases.append(step(phases[-1], rule))
    ship_min_x = min(c[0] for c in base_ship)
    phase_ok = []
    for ph in phases:
        s = {(x + 4, y, z) for x, y, z in ph}
        cur = cat | s
        rec = None
        for t in range(1, 120):
            cur = step(cur, rule)
            if cur == cat:
                rec = t
                break
        phase_ok.append(rec)
    # 5 consecutive shots spaced 33 ticks apart, injected at the stored position
    cur = set(cat)
    clean = True
    for s in range(v["shots"]):
        if cur & base_ship:
            clean = False
            break
        cur |= base_ship
        for _ in range(v["shot_spacing"]):
            cur = step(cur, rule)
    rec_final = None
    for t in range(1, 150):
        cur = step(cur, rule)
        if cur == cat:
            rec_final = t
            break
    far_ok = []
    for ph in phases:
        sft = {(x + 4, y, z) for x, y, z in ph}
        far_ok.append(far_approach(cat, sft, rule)[0])
    ok = still and clean and all(r is not None for r in phase_ok) and rec_final is not None and all(far_ok)
    return ok, (f"eater is a still life: {still}; far approach (>= 5 periods upstream, empty space) reaches the stored position with zero premature interaction, by phase: {far_ok}; single-shot recovery ticks by phase: {phase_ok}; "
                f"{v['shots']} consecutive shots every {v['shot_spacing']} ticks -> recovered exact eater "
                f"{rec_final} ticks after the last period: {rec_final is not None}")


def check_not_gate(p):
    v = p["verification"]
    rule = p["rule"]
    gun = {tuple(c) for c in v["parts"]["clock_gun"]}
    sig = {tuple(c) for c in v["parts"]["signal_ships"]}
    full = gun | sig
    T = v["t_read"]
    base_end = run(gun, rule, T)
    sig_end = run(full, rule, T)
    ztop = max(c[2] for c in gun)

    def out_ships(state):
        res = []
        debris = 0
        for c in components(state):
            if min(q[2] for q in c) > ztop:
                k = classify(c, rule)
                if k[0] == "ship" and k[1] == 5 and axis_dir(k[2]) == "+z":
                    res.append(max(q[2] for q in c))
                else:
                    debris += 1
        return sorted(res, reverse=True), debris

    b, db = out_ships(base_end)
    s, ds = out_ships(sig_end)
    bits = [1 if z in s else 0 for z in b[:4]]
    extra = [z for z in s if z not in b]
    ok = bits == v["expected_output"] and ds == 0 and db == 0 and not extra and len(b) >= 4
    return ok, (f"clock gun alone emits baseline +z stream; with signal {v['signal_bits']} the first 4 clock slots read "
                f"{bits} at t={T} (expected {v['expected_output']}); debris {ds}; unexpected extra ships {len(extra)}")


def check_and_gate(p):
    v = p["verification"]
    rule = p["rule"]
    A = {tuple(c) for c in v["parts"]["input_A"]}
    B = {tuple(c) for c in v["parts"]["input_B"]}
    T = v["ticks"]

    def summary(state):
        return [classify(c, rule) for c in components(state)]

    ab = summary(run(A | B, rule, T))
    a = summary(run(A, rule, T))
    b = summary(run(B, rule, T))
    out_ok = len(ab) == 1 and ab[0][0] == "ship" and ab[0][1] == v["out_period"] and tuple(ab[0][2]) == tuple(v["out_velocity"])
    a_ok = len(a) == 1 and a[0][0] == "ship" and a[0][1] == 5
    b_ok = len(b) == 1 and b[0][0] == "ship" and b[0][1] == 5
    ok = out_ok and a_ok and b_ok
    fmt = lambda ks: ", ".join(f"{k[0]} p{k[1]} {axis_dir(k[2]) if k[0] == 'ship' else ''}".strip() for k in ks) or "nothing"
    return ok, f"A+B -> {fmt(ab)}; A alone -> {fmt(a)}; B alone -> {fmt(b)}"


def check_reaction(p):
    v = p["verification"]
    rules = [p["rule"]] + v.get("also_check_rules", [])
    msgs = []
    ok_all = True
    for rule in rules:
        end = run({tuple(c) for c in p["cells"]}, rule, v["ticks"])
        cls = [classify(c, rule) for c in components(end)]
        ships = [k for k in cls if k[0] == "ship" and k[1] == v["expected_ship_period"]]
        debris = len(cls) - len(ships)
        vels = sorted(axis_dir(k[2]) for k in ships)
        want = sorted(axis_dir(tuple(w)) for w in v["expected_velocities"])
        ok = len(ships) == v["expected_ships"] and debris == v["expected_debris"] and vels == want
        ok_all = ok_all and ok
        msgs.append(f"{rule}: {len(ships)} c/{v['expected_ship_period']} ships {vels}, debris {debris} -> {'ok' if ok else 'MISMATCH'}")
    return ok_all, f"t={v['ticks']}: " + "; ".join(msgs)


def check_replicator(p):
    v = p["verification"]
    rule = p["rule"]
    init = {tuple(c) for c in p["cells"]}
    cyc = v["cycle"]
    cur = set(init)
    pops = [len(cur)]
    square_ok = True
    span_ok = True
    zmin0 = min(c[2] for c in cur)
    for t in range(1, v["cycles"] * cyc + 1):
        cur = step(cur, rule)
        if t % cyc == 0:
            k = t // cyc
            pops.append(len(cur))
            by_z = defaultdict(set)
            for x, y, z in cur:
                by_z[z].add((x, y))
            zs = sorted(by_z)
            if any(len(by_z[z]) != 4 or (max(a for a, b in by_z[z]) - min(a for a, b in by_z[z])) != 1 or
                   (max(b for a, b in by_z[z]) - min(b for a, b in by_z[z])) != 1 for z in zs):
                square_ok = False
            if zs[0] != zmin0 - t or zs[-1] != zmin0 + 3 + t:
                span_ok = False
    expect = [8 * 2 ** bin(k).count("1") for k in range(v["cycles"] + 1)]
    ok = pops == expect and square_ok and span_ok
    return ok, (f"pop at t=3k for k=0..{v['cycles']}: {pops[:9]}... matches 8*2^popcount(k): {pops == expect}; "
                f"all copies are 2x2 squares: {square_ok}; span grows at c/1 (z in [-t, t+3]): {span_ok}")


def check_puffer(p):
    v = p["verification"]
    rule, P = p["rule"], v["period"]
    init = {tuple(c) for c in p["cells"]}
    states = [set(init)]
    cur = set(init)
    for _ in range(v["ticks"]):
        cur = step(cur, rule)
        states.append(set(cur))
    t_s = 20  # after the seed has settled into the puffer + rail
    growth_ok = True
    head_ok = True
    rail_ok = True
    for t in range(t_s, v["ticks"] - P):
        a, b = states[t], states[t + P]
        if len(b) - len(a) != 2:
            growth_ok = False
        if min(c[0] for c in b) - min(c[0] for c in a) != -1:
            head_ok = False
        if max(c[0] for c in b) != max(c[0] for c in a):
            head_ok = False
        # static rail: cells well behind the head (>= 4 ahead of nothing; at least 4 cells behind the leading edge)
        lead = min(c[0] for c in a)
        rail_a = {c for c in a if c[0] >= lead + 4}
        rail_b = {c for c in b if c[0] >= lead + 4}
        if rail_a != rail_b:
            rail_ok = False
    ok = growth_ok and head_ok and rail_ok
    return ok, (f"t={t_s}..{v['ticks']}: head advances 1 cell in -x every {P} ticks (c/2): {head_ok}; "
                f"+2 cells per period: {growth_ok}; rail behind the head is static: {rail_ok}; "
                f"pop {len(states[t_s])} -> {len(states[v['ticks']])}")


# ----------------------------------------------------------------------------- Wave 8 checks

def _canon_shape(cells):
    """Canonical form of a small object under the 48 rotations/reflections."""
    import itertools
    best = None
    for perm in itertools.permutations(range(3)):
        for sg in itertools.product((1, -1), repeat=3):
            pts = [tuple(sg[i] * c[perm[i]] for i in range(3)) for c in cells]
            n, _ = normalize(pts)
            k = tuple(sorted(n))
            if best is None or k < best:
                best = k
    return best


def _ships_and_debris(comps_list, rule):
    ships, debris = [], []
    for c in comps_list:
        k = classify(c, rule)
        if k[0] == "ship":
            ships.append(k)
        else:
            debris.append((k[0], len(c)))
    return ships, debris


def check_latch_set(p):
    v = p["verification"]
    rule, P = p["rule"], v["period"]
    parts = v["parts"]
    cav = {tuple(c) for c in parts["cavity_state0"]}
    init = {tuple(c) for c in p["cells"]}
    ax = v["core_axis"]
    lo = min(c[ax] for c in cav)
    hi = max(c[ax] for c in cav)
    cav_still = step(cav, rule) == cav and len(cav) == v["cavity_cells"]
    # reference gun orbit restricted to its own cavity slab
    gun = {tuple(c) for c in v["reference_gun"]}
    glo = min(c[ax] for c in cav)  # placeholder, replaced below
    # align gun frame with cavity frame: the cavity is a subset of the gun
    orbit = []
    gg = set(gun)
    for _ in range(P):
        orbit.append(gg)
        gg = step(gg, rule)
    # cavity offset inside gun: find translation mapping cav onto subset of gun
    gm = mins(gun)
    cm = mins(cav)
    shift = tuple(gm[i] - cm[i] for i in range(3))
    cav_in_gun_frame = {(c[0] + shift[0], c[1] + shift[1], c[2] + shift[2]) for c in cav}
    aligned = cav_in_gun_frame <= gun
    g_lo = min(c[ax] for c in cav_in_gun_frame)
    g_hi = max(c[ax] for c in cav_in_gun_frame)
    gun_cores = [frozenset((c[0] - shift[0], c[1] - shift[1], c[2] - shift[2]) for c in s if g_lo <= c[ax] <= g_hi) for s in orbit]

    states = [set(init)]
    cur = set(init)
    for _ in range(v["ticks"]):
        cur = step(cur, rule)
        states.append(set(cur))
    core = lambda s: frozenset(c for c in s if lo <= c[ax] <= hi)
    lock = next((t for t in range(len(states)) if core(states[t]) in gun_cores), None)
    stays = lock is not None and all(core(states[t]) in gun_cores for t in range(lock, len(states)))
    per_ok = lock is not None and all(core(states[t + P]) == core(states[t]) for t in range(lock, len(states) - P))
    fundamental = per_ok and not any(core(states[lock + q]) == core(states[lock]) for q in range(1, P))
    end = states[v["ticks"]]
    outside = [c for c in components(end) if min(q[ax] for q in c) < lo or max(q[ax] for q in c) > hi]
    ships, debris = _ships_and_debris(outside, rule)
    pos = [k for k in ships if k[1] == 5 and k[2][ax] > 0]
    neg = [k for k in ships if k[1] == 5 and k[2][ax] < 0]
    ok = cav_still and aligned and stays and per_ok and fundamental and not debris and len(pos) >= v["periods"] and len(neg) >= v["periods"] and len(ships) == len(pos) + len(neg)
    return ok, (f"STATE 0 cavity is a {len(cav)}-cell still life: {cav_still}; core locked into the 56-cell gun orbit from t={lock} "
                f"and stays there: {stays}; core period {P} fundamental: {fundamental}; t={v['ticks']}: {len(pos)} +z and {len(neg)} -z c/5 readout ships, debris {len(debris)}")


def check_latch_reset(p):
    v = p["verification"]
    rule = p["rule"]
    cav = {tuple(c) for c in v["cavity_state0_reference"]}
    init = {tuple(c) for c in p["cells"]}
    cav_still = step(cav, rule) == cav and len(cav) == v["cavity_cells"]
    clo = mins(cav)
    chi = tuple(max(c[i] for c in cav) for i in range(3))
    cur = set(init)
    t_done = None
    for t in range(1, v["max_ticks"] + 1):
        cur = step(cur, rule)
        # restored = the cavity is present and every cell inside its bounding box belongs to it
        # (internal gun/shuttle ships sit inside that box, so this cannot fire early)
        inside = {c for c in cur if all(clo[i] <= c[i] <= chi[i] for i in range(3))}
        if cav <= cur and inside == cav:
            t_done = t
            break
    if t_done is None:
        return False, f"cavity not restored within {v['max_ticks']} ticks"
    # continue until escaping ships are separated from the cavity, then classify
    for _ in range(60):
        cur = step(cur, rule)
    rest = cur - cav
    ships, debris = _ships_and_debris(components(rest), rule)
    ok = cav_still and cav <= cur and not debris and len(ships) == v["expected_escaping_ships"]
    dirs = sorted(axis_dir(k[2]) for k in ships)
    return ok, (f"STATE 0 cavity is a {len(cav)}-cell still life: {cav_still}; exact cavity restored at t={t_done}; "
                f"afterwards cavity intact: {cav <= cur}; escaping ships {len(ships)} {dirs} (expected {v['expected_escaping_ships']}), debris {len(debris)}")


def check_latch_hold(p):
    v = p["verification"]
    rule, P = p["rule"], v["period"]
    cav = {tuple(c) for c in v["cavity_state0_reference"]}
    init = {tuple(c) for c in p["cells"]}
    bb0 = bbox(init)
    cav_still = step(cav, rule) == cav and len(cav) == v["cavity_cells"]
    cur = set(init)
    first = None
    bounded = True
    contains = True
    for t in range(1, v["cycles"] * P + 1):
        cur = step(cur, rule)
        bounded = bounded and bbox(cur) == bb0 and mins(cur) == mins(init)
        contains = contains and cav <= cur
        if cur == init and first is None:
            first = t
    ok = cav_still and first == P and bounded and contains and cav < init
    return ok, (f"STATE 0 cavity is a {len(cav)}-cell still life: {cav_still}; STATE 1 returns exactly to t=0 first at t={first} (expected {P}), "
                f"checked {v['cycles']} periods; stays inside its {bb0[0]}x{bb0[1]}x{bb0[2]} box (silent, no emissions): {bounded}; cavity intact throughout: {contains}")


def check_synthesis(p):
    v = p["verification"]
    rule = p["rule"]
    init = {tuple(c) for c in p["cells"]}
    cur = set(init)
    t_settle = None
    hist = []
    for t in range(1, v["check_until"] + 1):
        cur = step(cur, rule)
        if len(components(cur)) == 1 and classify(cur, rule)[0] == "still" and t_settle is None:
            t_settle = t
            result = set(cur)
        if t_settle is not None and cur != result:
            return False, f"result changed after settling at t={t}"
    if t_settle is None:
        return False, "did not settle to a still life"
    same_shape = _canon_shape(result) == _canon_shape({tuple(c) for c in v["expected_result"]})
    exact = normalize(result)[0] == normalize({tuple(c) for c in v["expected_result"]})[0]
    # functional test: the synthesized object must eat an incoming c/5 ship.
    # reuse the eater geometry stored for eater_4cell_tetrahedron: eater cells relative to a phase-0 +x ship.
    eater_file = os.path.join(PATTERNS, "eater_4cell_tetrahedron.json")
    ate = None
    if os.path.exists(eater_file):
        e = json.load(open(eater_file))
        cat = {tuple(c) for c in e["verification"]["parts"]["catalyst"]}
        ship = {tuple(c) for c in e["verification"]["parts"]["incoming_ship"]}
        # map result onto cat by trying rotations/reflections + translation
        import itertools
        placed = None
        for perm in itertools.permutations(range(3)):
            for sg in itertools.product((1, -1), repeat=3):
                pts = [tuple(sg[i] * c[perm[i]] for i in range(3)) for c in result]
                n, _ = normalize(pts)
                if n == normalize(cat)[0]:
                    mn = mins(pts)
                    d = tuple(mins(cat)[i] - mn[i] for i in range(3))
                    placed = {(q[0] + d[0], q[1] + d[1], q[2] + d[2]) for q in pts}
                    break
            if placed:
                break
        if placed == cat:
            trial = placed | ship
            for _ in range(v["eater_test_ticks"]):
                trial = step(trial, rule)
            ate = trial == cat
    ok = t_settle == v["settle_tick"] and len(result) == 4 and same_shape and exact and ate is True
    return ok, (f"settles to a single {len(result)}-cell still life at t={t_settle} (expected {v['settle_tick']}), unchanged to t={v['check_until']}; "
                f"identical to the 4-cell tetrahedron eater: {exact}; synthesized eater absorbs a c/5 test ship and recovers exactly: {ate}")


def ship_motion(ship, rule, max_p=12):
    """Fundamental period and displacement per period of a spaceship, or None."""
    n0, o0 = normalize(ship)
    cur = set(ship)
    for t in range(1, max_p + 1):
        cur = step(cur, rule)
        if not cur:
            return None
        nt, ot = normalize(cur)
        if nt == n0:
            d = tuple(ot[i] - o0[i] for i in range(3))
            return (t, d) if d != (0, 0, 0) else None
    return None


def chebyshev_gap(a, b):
    """Minimum Chebyshev distance between a cell of a and a cell of b."""
    return min(max(abs(x[i] - y[i]) for i in range(3)) for x in a for y in b)


def back_off(ship, disp, k):
    """Move `ship` k periods upstream (opposite to its displacement per period)."""
    return {(x - k * disp[0], y - k * disp[1], z - k * disp[2]) for x, y, z in ship}


def far_approach(cat, ship, rule, k_min=5, gap_min=5):
    """Back `ship` off upstream by k >= k_min periods so that it starts in empty space at
    Chebyshev distance >= gap_min from the catalyst, then fly it in for k * period ticks together
    with the catalyst. Returns (ok, info). ok means: the free ship returns to the stored ship after
    k * period ticks, the combined state equals catalyst + free ship at EVERY tick of the approach
    (zero premature interaction), and the arrival state is exactly the stored t = 0 state."""
    motion = ship_motion(ship, rule)
    if motion is None:
        return False, {"error": "incoming_ship is not a spaceship"}
    P, disp = motion
    k = k_min
    while chebyshev_gap(cat, back_off(ship, disp, k)) < gap_min:
        k += 1
    far = back_off(ship, disp, k)
    gap = chebyshev_gap(cat, far)
    free = set(far)
    free_hist = [set(free)]
    for _ in range(k * P):
        free = step(free, rule)
        free_hist.append(set(free))
    free_ok = free == set(ship)
    cur = set(cat) | far
    clean = cur == set(cat) | free_hist[0]
    first_bad = None
    for t in range(1, k * P + 1):
        cur = step(cur, rule)
        if cur != set(cat) | free_hist[t]:
            clean = False
            if first_bad is None:
                first_bad = t - k * P  # tick relative to the stored t = 0
    arrived = cur == set(cat) | set(ship)
    info = {"period": P, "disp": disp, "k": k, "ticks": k * P, "gap": gap, "far": far,
            "free_ok": free_ok, "clean": clean, "first_bad": first_bad, "arrived": arrived,
            "state": cur}
    return (free_ok and clean and arrived and k >= k_min and gap >= gap_min), info


def check_bays_eater(p):
    """Bays-rule eater, checked with a FAR APPROACH: the stored incoming glider is backed off
    upstream by k >= 5 periods so that it starts in empty space (Chebyshev distance >= 5 from the
    catalyst). It must fly in for k * period ticks with zero premature interaction and arrive at
    exactly the stored t = 0 configuration; then it must be absorbed, leaving exactly the catalyst.
    Multi-shot: `shots` consecutive gliders, each launched from the same far upstream position once
    the catalyst has recovered, must all be absorbed (no teleporting into the stored pocket)."""
    v = p["verification"]
    rule = p["rule"]
    cat = {tuple(c) for c in v["parts"]["catalyst"]}
    gl = {tuple(c) for c in v["parts"]["incoming_ship"]}
    still = step(cat, rule) == cat
    reach, info = far_approach(cat, gl, rule)
    if "error" in info:
        return False, info["error"]
    single = None
    if reach:
        cur = set(info["state"])
        for t in range(1, 150):
            cur = step(cur, rule)
            if cur == cat:
                single = t
                break
    # multi-shot far approach
    cur = set(cat)
    eaten = 0
    multi_ok = reach
    recs = []
    if reach:
        for s in range(v["shots"]):
            if cur != cat:
                multi_ok = False
                break
            ok_s, info_s = far_approach(cat, gl, rule)
            if not ok_s or info_s["far"] != info["far"]:
                multi_ok = False
                break
            cur = set(info_s["state"])
            rec = None
            for t in range(1, 150):
                cur = step(cur, rule)
                if cur == cat:
                    rec = t
                    break
            if rec is None:
                multi_ok = False
                break
            recs.append(rec)
            eaten += 1
    ok = still and reach and single is not None and multi_ok and eaten == v["shots"]
    bad = "" if info["first_bad"] is None else f" (first premature interaction at t={info['first_bad']})"
    return ok, (f"{len(cat)}-cell catalyst is a still life: {still}; far approach: glider backed off {info['k']} periods "
                f"({info['ticks']} ticks) upstream to Chebyshev distance {info['gap']} >= 5, flies in and reaches the "
                f"exact stored t=0 state with zero premature interaction: {reach}{bad}; absorbed, exact catalyst "
                f"{single} ticks after arrival: {single is not None}; {eaten}/{v['shots']} consecutive far-approach shots "
                f"absorbed, catalyst recovered exactly after each: {multi_ok and eaten == v['shots']}")


def check_synthesis_reflector(p):
    """Six isolated c/5 ships settle into the exact 16-cell 180-degree reflector."""
    v = p["verification"]
    rule = p["rule"]
    init = {tuple(c) for c in p["cells"]}
    comps0 = len(components(init))
    ships0 = all(classify(c, rule)[0] == "ship" for c in components(init))
    exp = {tuple(c) for c in v["expected_result"]}
    cur = set(init)
    t_settle = None
    stable_after = True
    for t in range(1, v["check_until"] + 1):
        cur = step(cur, rule)
        if t_settle is None and cur == exp:
            t_settle = t
        elif t_settle is not None and cur != exp:
            stable_after = False
    still = step(exp, rule) == exp
    ok = (comps0 == v["expected_components"] and ships0 and t_settle == v["settle_tick"]
          and stable_after and still)
    return ok, (f"t=0: {comps0} isolated components, all c/5 ships: {ships0}; settles to the exact "
                f"{len(exp)}-cell reflector at t={t_settle} (expected {v['settle_tick']}), unchanged to "
                f"t={v['check_until']}: {stable_after}; result is a still life: {still}")


CHECKS = {
    "gun": check_gun,
    "eventual_oscillator": check_eventual_oscillator,
    "oscillator": check_oscillator,
    "spaceship": check_spaceship,
    "reflector": check_reflector,
    "eater": check_eater,
    "not_gate": check_not_gate,
    "and_gate": check_and_gate,
    "reaction": check_reaction,
    "replicator": check_replicator,
    "puffer": check_puffer,
    "latch_set": check_latch_set,
    "latch_reset": check_latch_reset,
    "latch_hold": check_latch_hold,
    "synthesis": check_synthesis,
    "synthesis_reflector": check_synthesis_reflector,
    "bays_eater": check_bays_eater,
}


def load_txt(path):
    cells = []
    for line in open(path):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        cells.append(tuple(int(t) for t in line.split()))
    return cells


def consistency(p, json_path):
    errs = []
    cells = [tuple(c) for c in p["cells"]]
    if len(set(cells)) != len(cells):
        errs.append("duplicate cells")
    if len(cells) != p["cell_count"]:
        errs.append("cell_count mismatch")
    if list(bbox(cells)) != list(p["bounding_box"]):
        errs.append("bounding_box mismatch")
    if mins(cells) != (0, 0, 0):
        errs.append("not normalized")
    txt = os.path.splitext(json_path)[0] + ".txt"
    if not os.path.exists(txt):
        errs.append("missing .txt")
    elif sorted(load_txt(txt)) != sorted(cells):
        errs.append(".txt differs from .json")
    awi = p.get("also_works_in")
    if os.path.exists(txt):
        hdr = None
        for line in open(txt):
            if line.startswith("# also works in:"):
                hdr = [t.strip() for t in line.split(":", 1)[1].split(",") if t.strip()]
                break
        # rules contain commas, so compare the joined strings instead
        hdr_s = None
        for line in open(txt):
            if line.startswith("# also works in:"):
                hdr_s = line.split(":", 1)[1].strip()
                break
        if hdr_s != (", ".join(awi) if awi else None):
            errs.append(".txt 'also works in' header differs from .json also_works_in")
    parts = p.get("verification", {}).get("parts")
    if parts:
        allp = sorted(tuple(c) for v in parts.values() for c in v)
        if allp != sorted(cells):
            errs.append("parts do not partition cells")
    return errs


# ----------------------------------------------------------------------------- soup benchmark

SOUP_STOP = 12000  # stop tracking an individual soup once it exceeds this population (it has exploded)


def _soup_worker(args):
    """Simulate one seeded soup on the unbounded grid. Coordinates are encoded as single integers
    for speed; the result is identical to repeated verify.step(). Returns {tick: population or None},
    where None means the soup had already exceeded SOUP_STOP at an earlier tick (so it is exploded)."""
    rule, init, checkpoints = args
    S, B = parse_rule(rule)
    O, M = 8192, 16384
    offs = [a * M * M + b * M + c for a, b, c in NB]
    cs = {(x + O) * M * M + (y + O) * M + (z + O) for x, y, z in init}
    T = max(checkpoints)
    out = {}
    if 0 in checkpoints:
        out[0] = len(cs)
    for t in range(1, T + 1):
        cnt = {}
        get = cnt.get
        for k in cs:
            for d in offs:
                q = k + d
                cnt[q] = get(q, 0) + 1
        cs = {q for q, n in cnt.items() if ((n in S) if q in cs else (n in B))}
        if t in checkpoints:
            out[t] = len(cs)
        if len(cs) > SOUP_STOP:
            for t2 in checkpoints:
                if t2 > t:
                    out[t2] = None
            break
    return out


def soup_run(rule, n, box, dens, checkpoints, seed=20261218):
    """Run n seeded random soups in a box^3 cube at the given density (parallel over soups)."""
    rng = random.Random(seed)
    jobs = []
    for _ in range(n):
        init = [(x, y, z) for x in range(box) for y in range(box) for z in range(box) if rng.random() < dens]
        jobs.append((rule, init, list(checkpoints)))
    results = None
    try:
        import multiprocessing
        if multiprocessing.cpu_count() > 1:
            with multiprocessing.get_context("fork").Pool(min(multiprocessing.cpu_count(), n)) as pool:
                results = pool.map(_soup_worker, jobs, chunksize=1)
    except Exception:
        results = None
    if results is None:
        results = [_soup_worker(j) for j in jobs]
    out = {}
    for t in checkpoints:
        pops = [r[t] for r in results]
        died = sum(1 for q in pops if q == 0)
        exploded = sum(1 for q in pops if q is None or q > 5000)
        srt = sorted(pops, key=lambda q: float("inf") if q is None else q)
        med, mx = srt[len(srt) // 2], srt[-1]
        fmt = lambda q: f">{SOUP_STOP}" if q is None else str(q)
        out[t] = (died, exploded, fmt(med), fmt(mx))
    return out


def soup_benchmark():
    print("\nSeeded random-soup benchmark (unbounded grid, seed 20261218, 30 soups per condition,")
    print(f"run to the full tick limit; a soup is no longer tracked once it exceeds {SOUP_STOP} cells)")
    print("NOTE: S3-6/B6,8,11,12 is explosive on dense random soups: past t ~ 60 the soups expand cubically")
    print("(pop(t) ~ 0.005 t^3). It is tame only for sparse engineered glider collisions, where min(B) = 6")
    print("prevents c/1 halo blow-ups. Carter Bays' rules S4-5/B5 and S5-7/B6 are genuinely non-explosive.")
    hdr = (f"{'rule':18s} {'soups':>6s} {'box':>5s} {'density':>8s} {'ticks':>6s} {'died':>5s} "
           f"{'exploded':>9s} {'median pop':>11s} {'max pop':>8s}")
    print(hdr)
    print("-" * len(hdr))
    rows = [
        # (rule, soups, box, density, checkpoints)
        ("S3-6/B6,8,11,12", 30, 6, 0.35, [0, 60, 120, 150]),
        ("S3-6/B6,8,11,12", 30, 5, 0.30, [0, 50, 150]),
        ("S3-6/B6,8,11,12", 30, 4, 0.25, [0, 200]),
        ("S4-5/B5", 30, 6, 0.35, [0, 60, 200]),
        ("S5-7/B6", 30, 6, 0.35, [0, 60, 200]),
        ("S2,3,5/B4,10", 30, 6, 0.35, [0, 60]),
    ]
    summary = {}
    for rule, n, box, dens, cps in rows:
        res = soup_run(rule, n, box, dens, cps)
        for t in cps:
            died, exploded, med, mx = res[t]
            print(f"{rule:18s} {n:6d} {f'{box}^3':>5s} {dens:8.0%} {t:6d} {died:5d} {exploded:9d} {med:>11s} {mx:>8s}")
        summary[(rule, box)] = res
    print(f"exploded = population above 5000 at that tick; >{SOUP_STOP} = the soup had already passed "
          f"{SOUP_STOP} cells (and is still growing).")
    # Honest assertions: the benchmark must report the cubic explosion of S3-6/B6,8,11,12 and the
    # non-explosive behaviour of the Bays rules, otherwise it fails loudly.
    ours = summary[("S3-6/B6,8,11,12", 6)]
    checks = [
        ("S3-6/B6,8,11,12 6^3@35% at t=60: 0 exploded (the old cut-off)", ours[60][1] == 0),
        ("S3-6/B6,8,11,12 6^3@35% at t=150: all soups exploded", ours[150][1] == 30),
        ("S4-5/B5 6^3@35% at t=200: 0 exploded", summary[("S4-5/B5", 6)][200][1] == 0),
        ("S5-7/B6 6^3@35% at t=200: 0 exploded", summary[("S5-7/B6", 6)][200][1] == 0),
    ]
    ok = all(c for _, c in checks)
    for name, c in checks:
        print(f"  [{'ok' if c else 'MISMATCH'}] {name}")
    return ok


def main():
    files = sorted(glob.glob(os.path.join(PATTERNS, "*.json")))
    if not files:
        print("no patterns found in", PATTERNS)
        return 1
    print("3D Life discovery pack - exact infinite sparse-grid verification")
    print(f"{len(files)} pattern files in {PATTERNS}\n")
    results = []
    for f in files:
        p = json.load(open(f))
        errs = consistency(p, f)
        try:
            ok, detail = CHECKS[p["verification"]["type"]](p)
        except Exception as e:  # a crash is a failure, never a silent pass
            ok, detail = False, f"exception: {e!r}"
        if errs:
            ok = False
            detail += "; file errors: " + ", ".join(errs)
        results.append((p, ok, detail))

    # strict verification of every top-level "also_works_in" entry: re-run the pattern's own check
    # (same expected periods, displacements, directions, debris counts) under the alternative rule.
    awi_results = []
    for f in files:
        p = json.load(open(f))
        for r in p.get("also_works_in") or []:
            q = json.loads(json.dumps(p))
            q["rule"] = r
            try:
                parse_rule(r)
                ok, detail = CHECKS[q["verification"]["type"]](q)
            except Exception as e:
                ok, detail = False, f"exception: {e!r}"
            if r == p["rule"]:
                detail = "(same rule as the primary entry) " + detail
            awi_results.append((p["id"], r, ok, detail))

    w = max(len(p["id"]) for p, _, _ in results)
    print(f"{'pattern':{w}s}  {'rule':16s} {'cells':>5s}  {'result':6s}  details")
    print("-" * (w + 60))
    for p, ok, detail in results:
        print(f"{p['id']:{w}s}  {p['rule']:16s} {p['cell_count']:5d}  {'PASS' if ok else 'FAIL':6s}  {detail}")
    n_ok = sum(1 for _, ok, _ in results if ok)
    print("-" * (w + 60))
    print(f"{n_ok}/{len(results)} PASS" + ("  - 100% PASS" if n_ok == len(results) else "  - FAILURES PRESENT"))
    print("\nStrict 'also_works_in' verification (same check as the primary rule)")
    wa = max([len(a) for a, _, _, _ in awi_results] + [10])
    for pid, r, ok, detail in awi_results:
        print(f"{pid:{wa}s}  {r:18s} {'PASS' if ok else 'FAIL':6s}  {detail}")
    na_ok = sum(1 for _, _, ok, _ in awi_results if ok)
    print(f"{na_ok}/{len(awi_results)} also_works_in entries PASS" + ("  - 100% PASS" if na_ok == len(awi_results) else "  - FAILURES PRESENT"))
    awi_ok = na_ok == len(awi_results)
    # Multi-stage 3D circuits (half-adder, D-latch, NAND cascades)
    circ = os.path.join(HERE, "circuits", "verify_circuits.py")
    circ_ok = True
    if os.path.exists(circ):
        import subprocess
        print("\nMulti-stage 3D circuits (circuits/verify_circuits.py)")
        sys.stdout.flush()
        rc = subprocess.run([sys.executable, circ], cwd=os.path.join(HERE, "circuits")).returncode
        circ_ok = rc == 0
        print("circuits:", "PASS" if circ_ok else "FAIL")
    bench_ok = True
    if "--bench" in sys.argv:
        bench_ok = soup_benchmark()
    return 0 if (n_ok == len(results) and circ_ok and awi_ok and bench_ok) else 1


if __name__ == "__main__":
    sys.exit(main())
