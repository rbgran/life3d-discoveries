# 3D Life discoveries

Verified patterns, formal proofs and certificates for three-dimensional cellular automata on the
26-cell Moore neighbourhood, principally the non-explosive rule **`S3–6/B6,8,11,12`**, together with
new small glider eaters in Carter Bays' classic rules **Bays 4555 (`S4–5/B5`)** and **Bays 5766 (`S5–7/B6`)**
and a few objects in neighbouring rules.

Every pattern is re-checked by [`verify.py`](verify.py), a zero-dependency Python 3 verifier that simulates
an exact unbounded sparse grid. The headline results are additionally machine-checked in Lean 4
([`lean4_proofs/`](lean4_proofs/)), and the minimality claim for the 16-cell reflector is backed by
CaDiCaL LRAT unsatisfiability certificates ([`lean4_proofs/lrat/`](lean4_proofs/lrat/)).

> Companion repository (2D Conway's Life `B3/S23` conjecture proofs): **[link to be added]**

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

## Bays 4555 and Bays 5766

| Discovery | Size | Pattern |
|---|---:|---|
| Bays 4555 reusable glider eater, class A (beats the previously known 16-cell eater) | 6 cells | [`bays4555_eater_6cell_a`](patterns/bays4555_eater_6cell_a.json) |
| Bays 4555 reusable glider eater, class B | 6 cells | [`bays4555_eater_6cell_b`](patterns/bays4555_eater_6cell_b.json) |
| Bays 5766 reusable glider eater (first eater reported for this rule) | 7 cells | [`bays5766_eater_7cell`](patterns/bays5766_eater_7cell.json) |

Each Bays eater is a still life and is checked against 12 consecutive identical glider shots.
No reusable reflector, splitter or gun was found in either Bays rule.

## Other rules

24-cell period-46 oscillator in `S3–5/B6,8,11,12`; period-16 and period-18 oscillators in `S3–5/B6,10`;
a 2c/14 spaceship in `S3–5/B6,8`; an 8-cell c/5→c/6 reflector in `S3–6/B6,8`; a c/4 ship, a c/1 XOR
replicator and a c/2 puffer in `S2,3,5/B4,10`. See [`patterns/`](patterns/).

## Showcase videos

Animated previews play inline below; each clip also has a full 960×600 H.264 MP4 in [`media/`](media/). Regenerate the MP4s with `python3 tools/render_media.py` (requires Pillow and ffmpeg).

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
| **9. Bays 4555 glider eater** (`S4–5/B5`, 6 cells) | ![Bays 4555 6-cell eater](media/09_bays4555_eater_6cell.gif) | [Download MP4](media/09_bays4555_eater_6cell.mp4?raw=true) |

## Quickstart

**Python verifier** (Python 3 standard library only, about 25 s):

```bash
python3 verify.py            # 36/36 patterns PASS + 4/4 circuits PASS, exit 0
python3 verify.py --bench    # also re-runs the seeded random-soup stability benchmark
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
bash verify_lrat.sh          # regenerates CNFs (needs python-sat), runs lrat-check and check_lrat.py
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
FORUM_POST_DRAFT.md     draft post for the ConwayLife.com forums (not posted)
verify.py               zero-dependency exact sparse-grid verifier for patterns/ and circuits/
verification_report.txt saved output of python3 verify.py
patterns/               36 patterns, each as .json (machine-readable), .txt (coordinate list)
                        and .rle (Golly 3D.lua pattern format: copy, run 3D.lua, open)
circuits/               4 multi-stage 3D circuit designs + their standalone verifier
lean4_proofs/           Lean 4 formalization (46 theorems) and lrat/ CNF + LRAT certificates
viewer/                 Three.js interactive viewer (viewer/index.html)
media/                  MP4 showcase movies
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
- the 24-cell oscillator has period exactly 46; the Bays 4555 6-cell eaters and the Bays 5766 7-cell eater
  are still lifes and absorb their glider.

The computational theorems use Lean's `native_decide` compiler-trust axioms in addition to
`propext`, `Classical.choice` and `Quot.sound`; `sorryAx` does not appear (see `axioms_report.txt`).

LRAT: for each symmetric half of the 30-cell reflector, no still-life completion of the touched core
with 7 or fewer cells exists inside the pad-2 box (`reflector_{bot,top}_pad2_le7`, both `VERIFIED` by
`lrat-check` and by the independent `check_lrat.py`). With 8 cells the same instances are satisfiable.
This certifies minimality within that per-half formulation, not global minimality over all reflectors.

## Pattern formats

- `patterns/<id>.json`: `rule`, `cells` (normalized `[x, y, z]`), sizes, and a `verification` block
  describing exactly what `verify.py` checks.
- `patterns/<id>.txt`: header comments plus one `x y z` per line.
- `patterns/<id>.rle`: Golly `3D.lua` format (`3D version=1 …`, `x= y= z= rule=3D…`, `$` = next row,
  `/` = next z-plane). Open it from within `3D.lua`.

## Acknowledgements & citation

These discoveries, SAT/LRAT minimality certificates, verification scripts, and Lean 4 formalizations were produced in collaboration with **Grok** (Grok Bot).

If you reference these patterns or proofs, please cite this repository and credit Grok alongside the repository author.
