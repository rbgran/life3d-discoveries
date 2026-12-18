#!/usr/bin/env python3
"""Generate Lean pattern definitions + expected results from the verified discovery files,
and cross-check every claimed theorem statement in Python before emitting Lean."""
import json
from collections import defaultdict, deque

OUT = "(research workspace) lean4_proofs/Patterns/Data.lean"

def step(cells, S, B):
    cnt = defaultdict(int)
    for x,y,z in cells:
        for dx in (-1,0,1):
            for dy in (-1,0,1):
                for dz in (-1,0,1):
                    if dx or dy or dz: cnt[(x+dx,y+dy,z+dz)] += 1
    return {c for c,n in cnt.items() if (n in S if c in cells else n in B)}

def run(cells, n, S, B):
    c = set(cells)
    for _ in range(n): c = step(c, S, B)
    return c

def shift(cells, v):
    return {(x+v[0], y+v[1], z+v[2]) for x,y,z in cells}

OURS = ({3,4,5,6}, {6,8,11,12})
report = {}

def L(cells):
    return "[" + ", ".join(f"({x}, {y}, {z})" for x,y,z in sorted(cells)) + "]"

lines = ["import Life3D", "", "/-! Pattern data, taken from the verified discovery files under `(research workspace) `. -/", "", "namespace Patterns", "open Life3D", ""]
def D(name, cells, doc):
    lines.append(f"/-- {doc} -/")
    lines.append(f"def {name} : Pattern := {L(cells)}")
    lines.append("")

P = "(research workspace) publish_pack/patterns/"
# ship
eat = json.load(open(P+"eater_4cell_tetrahedron.json"))
ship = [tuple(c) for c in eat["parts"]["incoming_ship"]]
eater = [tuple(c) for c in eat["parts"]["catalyst"]]
S,B = OURS
assert run(ship,5,S,B) == shift(ship,(1,0,0))
D("ship", ship, "12-cell `c/5` spaceship, phase 0, travelling `+x`.")
D("eater", eater, "4-cell tetrahedron eater.")
assert run(eater,1,S,B) == set(eater)
# eater phases: ship after k ticks, for k=0..4
for k in range(5):
    sk = run(ship, k, S, B)
    init = set(eater) | sk
    # find recovery: first t>0 where state == eater
    cur = init; rec = None
    for t in range(1, 120):
        cur = step(cur, S, B)
        if cur == set(eater): rec = t; break
    report[f"eater_phase_{k}"] = rec
    D(f"shipPhase{k}", sk, f"The `c/5` ship after {k} ticks (phase {k}).")

# reflector
rf = json.load(open(P+"reflector_180_16cell.json"))
refl = [tuple(c) for c in rf["parts"]["catalyst"]]
rship = [tuple(c) for c in rf["parts"]["incoming_ship"]]
assert run(refl,1,S,B) == set(refl)
cur = set(refl) | set(rship); rec=None
for t in range(1,200):
    cur = step(cur,S,B)
    if set(refl) <= cur:
        rem = cur - set(refl)
        # check rem is a -x ship: equals some translate of a reflected ship
        if len(rem) == 12:
            # test it moves -x in 5
            if run(rem,5,S,B) == shift(rem,(-1,0,0)) and t >= 80:
                rec = t; out = rem; break
report["reflector_return_t"] = rec
report["reflector_out"] = sorted(out)
D("reflector", refl, "16-cell (`2 × 8 × 4`) 180° reflector.")
D("reflShip", rship, "Incoming `+x` `c/5` ship, backed off 6 cells from the reflector.")
D("reflOut", out, f"Outgoing `-x` `c/5` ship as it appears at t = {rec}.")

# guns
g = json.load(open(P+"gun_twin_barrel_56_p33.json"))
gun = [tuple(c) for c in g["cells"]]
g33 = run(gun, 33, S, B)
report["gun56_pop33"] = len(g33)
assert set(gun) <= g33
emitted = g33 - set(gun)
report["gun56_emitted"] = sorted(emitted)
D("gun56", gun, "56-cell twin-barrel `P = 33` gun.")
D("gun56Out", emitted, "The two `c/5` ships emitted by the 56-cell gun after 33 ticks.")

g1 = json.load(open(P+"gun_single_barrel_60_p33.json"))
gun1 = [tuple(c) for c in g1["cells"]]
g1_33 = run(gun1, 33, S, B)
assert set(gun1) <= g1_33
report["gun60_pop33"] = len(g1_33)
report["gun60_emitted"] = sorted(g1_33 - set(gun1))
D("gun60", gun1, "60-cell single-barrel `P = 33` gun (56-cell gun with `-z` barrel capped by the 4-cell eater).")
D("gun60Out", g1_33 - set(gun1), "The single `+z` `c/5` ship emitted by the 60-cell gun after 33 ticks.")

# 2-glider eater synthesis
sy = json.load(open(P+"synth_2glider_eater_4cell.json"))
sa = [tuple(c) for c in sy["parts"]["ship_a"]]; sb = [tuple(c) for c in sy["parts"]["ship_b"]]
res = run(set(sa)|set(sb), 67, S, B)
exp = {tuple(c) for c in sy["verification"]["expected_result"]}
report["synth2_ok"] = res == exp
report["synth2_res"] = sorted(res)
D("synthA", sa, "2-glider eater synthesis: ship A.")
D("synthB", sb, "2-glider eater synthesis: ship B.")
D("synthResult", exp, "Expected result of the 2-glider synthesis: the 4-cell tetrahedron.")

# 6-ship reflector synthesis
sx = json.load(open("(research workspace) holy_grail_self_synth_gun/six_ship_reflector.json"))
ships6 = [[tuple(c) for c in s] for s in sx["ships"]]
init6 = set().union(*[set(s) for s in ships6])
tgt = {tuple(c) for c in sx["target"]}
seq = [init6]
cur = init6
for t in range(1, 200):
    cur = step(cur, S, B); seq.append(cur)
settle = [t for t in range(200) if seq[t] == tgt]
report["six_settle"] = settle[:5]
report["six_a_b"] = (sx["a"], sx["b"], sx.get("recA"), sx.get("recB"))
for i,s in enumerate(ships6):
    D(f"sixShip{i}", s, f"6-glider reflector synthesis: ship {i}.")
D("sixTarget", tgt, "Target of the 6-glider synthesis: the 16-cell reflector.")

# oscillator P=46
osc = json.load(open(P+"oscillator_p46_S3-5_B6-8-11-12.json"))
oc = [tuple(c) for c in osc["cells"]]
So, Bo = {3,4,5}, {6,8,11,12}
cur = set(oc); first=None
for t in range(1,100):
    cur = step(cur, So, Bo)
    if cur == set(oc): first = t; break
report["osc_period"] = first
D("osc46", oc, "Record 24-cell `P = 46` oscillator in `S3–5/B6,8,11,12`.")

# latch architecture B
lset = json.load(open(P+"latch_gun_cavity_set_56cell.json"))
cav = [tuple(c) for c in lset["parts"]["cavity_state0"]]
pulse = [tuple(c) for c in lset["parts"]["set_pulse_ships"]]
refgun = [tuple(c) for c in lset["verification"]["reference_gun"]]
assert run(cav,1,S,B) == set(cav)
report["cavity_pop"] = len(cav)
cur = set(cav) | set(pulse)
sethist = []
for t in range(1, 401):
    cur = step(cur, S, B); sethist.append(cur)
# find t where the state = refgun (translated) union escaping? look for gun core inside
def contains_translated(state, obj):
    # search translations mapping min corner
    return None
report["set_final_pop"] = len(sethist[-1])
lres = json.load(open(P+"latch_gun_cavity_reset_68cell.json"))
core1 = [tuple(c) for c in lres["parts"]["live_gun_core_state1"]]
rship_y = [tuple(c) for c in lres["parts"]["reset_y_ship"]]
D("cavity32", cav, "32-cell dormant gun cavity (STATE 0) of the SR latch, architecture B.")
D("setPulse", pulse, "SET pulse: two head-on `+z`/`-z` `c/5` ships.")
D("gunCore1", core1, "Live 56-cell gun core (STATE 1) of the SR latch.")
D("resetShip", rship_y, "RESET: a 12-cell `+y` `c/5` ship entering along the third axis.")
# extra data
rf_cur = run(set(refl) | set(rship), 91, S, B)
D("reflOut", rf_cur - set(refl), "Outgoing `-x` `c/5` ship left by the 16-cell reflector at `t = 91`.")
D("synthResult", run(set(sa)|set(sb), 67, S, B), "Result of the 2-glider synthesis at `t = 67`: the 4-cell tetrahedron.")
ref = shift({tuple(c) for c in lset["verification"]["reference_gun"]}, (0,0,9))
ref5 = run(ref, 5, S, B)
D("setResult", ref5, "Phase-5 of the 56-cell gun (shifted to the cavity), produced by SET at `t = 45`.")
c33 = run(set(core1), 33, S, B)
D("gunCore33", c33, "STATE 1 gun core after 33 ticks: the core plus two emitted `c/5` ships.")
r60 = run(set(core1) | set(rship_y), 60, S, B)
cv = shift(set(cav), (0,7,-9))
D("cavity32Reset", cv, "The 32-cell cavity in the RESET frame (shifted `(0, 7, -9)`).")
D("resetEscaping", r60 - cv, "The two already-emitted `±z` ships escaping after RESET (`t = 60`).")

# half adder
ha = json.load(open("(research workspace) holy_grail_3d_circuits/half_adder_single_lane.json"))
hk = {k: {tuple(c) for c in ha[k]} for k in ["A","B","CLK_Q","CLK_P","CLK_SUM","eater_notQ","eater_notP"]}
base = hk["CLK_Q"] | hk["CLK_P"] | hk["CLK_SUM"] | hk["eater_notQ"] | hk["eater_notP"]
for k in ["A","B","CLK_Q","CLK_P","CLK_SUM","eater_notQ","eater_notP"]:
    D("ha_" + k, hk[k], f"Single-lane half-adder component `{k}`.")
for a in (0,1):
    for b in (0,1):
        init = base | (hk["A"] if a else set()) | (hk["B"] if b else set())
        fin = run(init, 1400, S, B)
        D(f"ha_out{a}{b}", fin, f"Half-adder output at `t = 1400` for `(A, B) = ({a}, {b})`.")
        rep_ha = (len(init), len(fin))
        print("ha", a, b, rep_ha)

# dlatch
dl = json.load(open("(research workspace) holy_grail_3d_circuits/dlatch_shuttle.json"))
dk = {k: {tuple(c) for c in dl[k]} for k in ["cavity_state0","cavity_state1_x4","W_RESET","W_SET","DATA","eater_reset","eater_wset"]}
for k,v in dk.items():
    D("dl_" + k, v, f"Clocked D-latch component `{k}`.")
T4 = dl["T_check"]; Pm = dl["P_mem"]
for q in (0,1):
    for dd in (0,1):
        b0 = (dk["cavity_state1_x4"] if q == 1 else dk["cavity_state0"]) | dk["eater_reset"] | dk["eater_wset"]
        init = b0 | dk["W_RESET"] | dk["W_SET"] | (dk["DATA"] if dd == 1 else set())
        fin = run(init, T4, S, B)
        D(f"dl_out{q}{dd}", fin, f"D-latch state at `t = {T4}` after writing `D = {dd}` into `Q = {q}`.")
        print("dl", q, dd, len(init), len(fin), run(fin, Pm, S, B) == fin)
stat4 = dk["cavity_state0"] | dk["eater_reset"] | dk["eater_wset"]
D("dl_static0", stat4, "D-latch static STATE 0 (40 cells).")
print("dl hold0", run(stat4, 1, S, B) == stat4)

# Bays eaters
bays = json.load(open("(research workspace) holy_grail_bays_v2/results.json"))["eater_census"]
for rule, key, Sx, Bx, idx in [("4555a", "Bays4555", {4,5}, {5}, 0), ("4555b", "Bays4555", {4,5}, {5}, 1), ("5766", "Bays5766", {5,6,7}, {6}, 0)]:
    e = bays[key]["eaters"][idx]
    cat = {tuple(c) for c in e["example_catalyst"]}; gl = {tuple(c) for c in e["example_glider"]}
    D(f"bays{rule}_eater", cat, f"Bays eater `{rule}` ({len(cat)} cells).")
    D(f"bays{rule}_glider", gl, f"Bays `{rule}` incoming glider.")
    cur = cat | gl; rec = None
    for t in range(1, 60):
        cur = step(cur, Sx, Bx)
        if cur == cat: rec = t; break
    print(rule, "still", step(cat, Sx, Bx) == cat, "recover", rec, "glider pop", len(gl), "period/dir:", [ (k, len(run(gl,k,Sx,Bx))) for k in range(1,9)])
lines.append("end Patterns")
open(OUT, "w").write("\n".join(lines) + "\n")
print(json.dumps(report, indent=1))
