# 3D Life discoveries

Verified patterns, formal proofs and certificates for three-dimensional cellular automata on the
26-cell Moore neighbourhood, principally **`S3–6/B6,8,11,12`**, together with a new small glider eater in
Carter Bays' classic rule **Bays 5766 (`S5–7/B6`)** and a few objects in neighbouring rules.

`S3–6/B6,8,11,12` is **explosive on dense random soups**: after roughly 60 ticks such soups expand without bound
(cubically, population ≈ 0.005·t³), unlike Bays' genuinely non-explosive rules `S4–5/B5` and `S5–7/B6`
(see the benchmark at the end of [`verification_report.txt`](verification_report.txt)). It is, however,
**non-explosive / tame for sparse engineered glider collisions**: because the smallest birth count is 6,
isolated ships and their collisions do not blow up into c/1 halos, which is what makes the guns, eaters,
reflectors, latches and circuits below possible.

Every pattern is re-checked by [`verify.py`](verify.py), a zero-dependency Python 3 verifier that simulates
an exact unbounded sparse grid. The headline results are additionally machine-checked in Lean 4
([`lean4_proofs/`](lean4_proofs/)), and the minimality claim for the 16-cell reflector is backed by
CaDiCaL LRAT unsatisfiability certificates ([`lean4_proofs/lrat/`](lean4_proofs/lrat/)).

> Companion repository (2D Conway's Life `B3/S23` conjecture proofs): **[rbgran/life2d-conjectures](https://github.com/rbgran/life2d-conjectures)**

## Highlights in `S3–6/B6,8,11,12`

| Discovery | Size | Pattern |
|---|---:|---|
| Twin-barrel 3D glider gun, period 33 (minimized from 84 cells) | 56 cells | [`gun_twin_barrel_56_p33`](patterns/gun_twin_barrel_56_p33.json) |
| Single-barrel 3D glider gun, period 33 | 60 cells | [`gun_single_barrel_60_p33`](patterns/gun_single_barrel_60_p33.json) |
| Gun families with periods `33 + 10k` and `76 + 20k` (same 56/84 cells) | 56 / 84 cells | [`gun_twin_barrel_56_family_p43`](patterns/gun_twin_barrel_56_family_p43.json) … |
| Reusable 180° reflector for the c/5 ship (minimal per symmetric half, LRAT-certified) | 16 cells | [`reflector_180_16cell`](patterns/reflector_180_16cell.json) |
| Reusable c/5 eater (tetrahedron), eats every ship phase | 4 cells | [`eater_4cell_tetrahedron`](patterns/eater_4cell_tetrahedron.json) |
| Gun-cavity SR memory latch (SET ignites a P=33 gun readout, RESET extinguishes) | 32-cell cavity | [`latch_gun_cavity_set_56cell`](patterns/latch_gun_cavity_set_56cell.json), [`latch_gun_cavity_reset_68cell`](patterns/latch_gun_cavity_reset_68cell.json) |
| Silent shuttle SR memory latch (STATE 1 oscillates with P=124, no emissions) | 32-cell cavity | [`latch_shuttle_hold1_44cell`](patterns/latch_shuttle_hold1_44cell.json), [`latch_shuttle_reset_60cell`](patterns/latch_shuttle_reset_60cell.json) |
| Live gun-fed NOT gate; 2-gun P=33 NOT oscillator; 90° AND gate | 112 / 184 / 28 cells | [`not_gate_gun_fed_112`](patterns/not_gate_gun_fed_112.json), [`not_oscillator_2gun_184_p33`](patterns/not_oscillator_2gun_184_p33.json), [`and_gate_90deg_sample`](patterns/and_gate_90deg_sample.json) |
| 2-ship synthesis of the 4-cell eater | 24 cells | [`synth_2glider_eater_4cell`](patterns/synth_2glider_eater_4cell.json) |
| 6-ship synthesis of the 16-cell reflector | 80 cells | [`synth_6glider_reflector_16cell`](patterns/synth_6glider_reflector_16cell.json) |
| Multi-stage circuits: single-lane half-adder, clocked D-latch, NAND→FANOUT cascade, gun-clocked NAND | see [`circuits/`](circuits/) | [`circuits/verify_circuits.py`](circuits/verify_circuits.py) |

The guns are built from a zero-debris 24-cell `2 × c/5 → 4 × c/5` cross-multiplier
([`multiplier_2to4_cross_24cell`](patterns/multiplier_2to4_cross_24cell.json)) closed by two facing
16-cell 180° reflectors.

## Bays 5766

| Discovery | Size | Pattern |
|---|---:|---|
| Bays 5766 reusable glider eater (first eater reported for this rule) | 7 cells | [`bays5766_eater_7cell`](patterns/bays5766_eater_7cell.json) |

The eater is a still life. `verify.py` checks it with a **far approach**: the stored glider is backed off
5 periods (20 ticks) upstream into empty space (Chebyshev distance 7 from the eater), flies in for 20 ticks
and must reach exactly the stored `t = 0` configuration with zero premature interaction; it is then absorbed,
and 12 consecutive gliders, each launched from the same far upstream position after the eater has recovered,
are all absorbed. The same far-approach reachability check is applied to the `S3–6/B6,8,11,12` 4-cell eater
(all 5 phases) and to the reflectors.

Two 6-cell Bays 4555 (`S4–5/B5`) "glider eaters" included in an earlier version of this repository have been
**withdrawn**: their stored `t = 0` state placed the glider right next to the catalyst, and a glider flying in
from empty space interacts prematurely and destroys the catalyst, so they were unreachable artifacts.

## Other rules

24-cell period-46 oscillator in `S3–5/B6,8,11,12`; period-16 and period-18 oscillators in `S3–5/B6,10`;
a 2c/14 spaceship in `S3–5/B6,8`; an 8-cell c/5→c/6 reflector in `S3–6/B6,8`; a c/4 ship, a c/1 XOR
replicator and a c/2 puffer in `S2,3,5/B4,10`. See [`patterns/`](patterns/).

## Showcase videos

Animated previews play inline below; each clip also has a full 960×600 H.264 MP4 in [`media/`](media/). Regenerate the MP4s and GIF previews with `python3 tools/render_media.py` (requires Pillow and ffmpeg).

| Discovery | Preview | Full MP4 |
|---|---|---|
| **1. Twin-barrel 3D glider gun** (`S3–6/B6,8,11,12`, 56 cells, P=33) | ![Twin-barrel gun](media/01_twin_barrel_gun_56_p33.gif) | [Download MP4](media/01_twin_barrel_gun_56_p33.mp4?raw=true) |
| **2. Single-barrel 3D glider gun** (`S3–6/B6,8,11,12`, 60 cells, P=33) | ![Single-barrel gun](media/02_single_barrel_gun_60_p33.gif) | [Download MP4](media/02_single_barrel_gun_60_p33.mp4?raw=true) |
| **3. Reusable 180° reflector** (`S3–6/B6,8,11,12`, 16 cells, minimal per half) | ![180° reflector](media/03_reflector_180_16cell.gif) | [Download MP4](media/03_reflector_180_16cell.mp4?raw=true) |
| **4. Reusable tetrahedral eater** (`S3–6/B6,8,11,12`, 4 cells) | ![4-cell eater](media/04_eater_4cell_tetrahedron.gif) | [Download MP4](media/04_eater_4cell_tetrahedron.mp4?raw=true) |
| **5. Gun-cavity SR latch — SET** (`S3–6/B6,8,11,12`, ignites P=33 gun) | ![Gun-cavity SR latch](media/05_sr_latch_gun_cavity_set.gif) | [Download MP4](media/05_sr_latch_gun_cavity_set.mp4?raw=true) |
| **6. Silent shuttle SR latch** (`S3–6/B6,8,11,12`, STATE 1, P=124) | ![Silent shuttle latch](media/06_silent_shuttle_latch_p124.gif) | [Download MP4](media/06_silent_shuttle_latch_p124.mp4?raw=true) |
| **7. 6-ship reflector synthesis** (`S3–6/B6,8,11,12`, 80 cells → 16-cell reflector) | ![6-ship synthesis](media/07_synth_6ships_to_reflector.gif) | [Download MP4](media/07_synth_6ships_to_reflector.mp4?raw=true) |
| **8. Period-46 oscillator** (`S3–5/B6,8,11,12`, 24 cells) | ![Period-46 oscillator](media/08_oscillator_p46.gif) | [Download MP4](media/08_oscillator_p46.mp4?raw=true) |
| **9. Bays 5766 glider eater** (`S5–7/B6`, 7 cells, glider arrives from empty space) | ![Bays 5766 7-cell eater](media/09_bays5766_eater_7cell.gif) | [Download MP4](media/09_bays5766_eater_7cell.mp4?raw=true) |

## Quickstart

**Python verifier** (Python 3 standard library only, about 25 s):

```bash
python3 verify.py            # 34/34 patterns PASS + 15/15 also_works_in entries PASS + 4/4 circuits PASS, exit 0
python3 verify.py --bench    # also re-runs the seeded random-soup benchmark out to t = 150..200
```

**Lean 4 proof suite** (Lean 4.37.1 via elan, no Mathlib):

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd lean4_proofs
lake build                   # 0 errors, 0 warnings, 0 sorry
lake env lean Axioms.lean    # #print axioms (saved in axioms_report.txt)
```

**LRAT certificates** (reflector minimality):

```bash
cd lean4_proofs/lrat
bash verify_lrat.sh          # compiles lrat-check from tools/lrat-check.c (Linux and macOS), regenerates
                             # CNFs (needs python-sat), runs lrat-check and check_lrat.py
```

**Interactive viewer** (Three.js, vendored; browsers block ES modules loaded via `file://`, so serve it):

```bash
python3 -m http.server 8000
# open http://localhost:8000/viewer/
```

**Showcase movies**: See [Showcase videos](#showcase-videos) above (regenerate with `python3 tools/render_media.py`).

## Repository layout

```
README.md               this file
verify.py               zero-dependency exact sparse-grid verifier for patterns/ and circuits/
verification_report.txt saved output of python3 verify.py
patterns/               34 patterns, each as .json (machine-readable), .txt (coordinate list)
                        and .rle3 (Golly 3D pattern)
circuits/               4 multi-stage 3D circuit designs + their standalone verifier
lean4_proofs/           Lean 4 formalization (91 theorem/lemma declarations in Theorems/) and lrat/ CNF + LRAT certificates
viewer/                 Three.js interactive viewer (viewer/index.html)
media/                  MP4 showcase movies and GIF previews
tools/                  render_media.py, build_viewer_data.py
```

## What is formally proved

Lean 4 (`lean4_proofs/Theorems/`), checked by `native_decide` on a proved-equivalent fast simulator:

- the 12-cell c/5 ship has period 5 and moves one cell per period;
- the 4-cell eater is a still life and absorbs the c/5 ship in all 5 phases;
- the 16-cell reflector is a still life and returns an incoming c/5 ship as a −x c/5 ship;
- the 56-cell twin-barrel and 60-cell single-barrel guns emit c/5 ships every 33 ticks;
- the gun-cavity SR latch: HOLD 0, SET (result is the gun), HOLD 1, RESET (cavity restored);
- 2-ship synthesis of the eater and 6-ship synthesis of the reflector;
- the single-lane half-adder truth table and the clocked D-latch write/hold transitions;
- the 56-cell and 60-cell guns keep emitting undisturbed c/5 ships over 2 and 3 full periods
  (multi-period non-interference);
- the synthesis inputs are isolated c/5 ships at `t = 0` (2-ship and 6-ship syntheses);
- the single-lane half-adder outputs are characterised: `(0,0)` leaves purely the two static eaters,
  `(0,1)` and `(1,0)` give the same output (single-lane SUM) consisting of the eaters plus a `+x` c/5 ship,
  and `(1,1)` gives the eaters plus a `−z` c/5 ship;
- the 24-cell oscillator has period exactly 46; the Bays 5766 7-cell eater is a still life, and a glider
  started 5 periods upstream in empty space reaches the stored `t = 0` state after 20 ticks and is absorbed
  6 ticks later.

The computational theorems use Lean's `native_decide` compiler-trust axioms in addition to
`propext`, `Classical.choice` and `Quot.sound`; `sorryAx` does not appear (see `axioms_report.txt`).

LRAT: for each symmetric half of the 30-cell reflector, no still-life completion of the touched core
with 7 or fewer cells exists inside the pad-2 box (`reflector_{bot,top}_pad2_le7`, both `VERIFIED` by
`lrat-check` and by the independent `check_lrat.py`). With 8 cells the same instances are satisfiable.
This certifies minimality within that per-half formulation, not global minimality over all reflectors.

Unbounded ℤ³ strengthening (Lean 4, [`lean4_proofs/Theorems/ReflectorMinimality.lean`](lean4_proofs/Theorems/ReflectorMinimality.lean),
kernel proof using only `propext`, `Classical.choice`, `Quot.sound`; no `native_decide`, no SAT certificate):
for the bottom half's touched core `{(6,4,6), (6,4,7), (7,4,5), (7,4,8)}` and the top half's core
`{(6,9,6), (6,9,7), (7,9,5), (7,9,8)}`, **every** still life of `S3–6/B6,8,11,12` anywhere on ℤ³ that contains a
half's 4 core cells has at least 8 cells (`bot_half_core_still_life_ge_8`, `top_half_core_still_life_ge_8`), and
every still life containing both cores has at least 16 cells (`both_halves_core_still_life_ge_16`). This drops
both the pad-2 box and the forced-dead corridor of the SAT formulation. The argument: each outer core cell
(`(7,4,5)`, `(7,4,8)`) is live and so needs at least 3 live neighbours, but has only one neighbour inside the
core, hence needs 2 further live cells outside the core; the two outer cells are 3 apart in `z`, so their Moore
neighbourhoods are disjoint, giving 4 + 2 + 2 = 8 cells per half, and the halves are 5 apart in `y`, giving 16.

## Pattern formats

- `patterns/<id>.json`: `rule`, `cells` (normalized `[x, y, z]`), sizes, and a `verification` block
  describing exactly what `verify.py` checks.
- `patterns/<id>.txt`: header comments plus one `x y z` per line.
- `patterns/<id>.rle3`: Golly `3D.lua` format (`3D version=1 …`, `x= y= z= rule=3D…`, `$` = next row,
  `/` = next z-plane). Open the file directly in Golly to launch `3D.lua` automatically.

## Acknowledgements & citation

These discoveries, SAT/LRAT minimality certificates, verification scripts, and Lean 4 formalizations were produced in collaboration with **Grok** (Grok Bot).

If you reference these patterns or proofs, please cite this repository and credit Grok alongside the repository author.
