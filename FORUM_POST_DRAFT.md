<!-- DRAFT — not posted. Fill in the repository link before posting. -->

**Subject:** 3D Life in S3-6/B6,8,11,12: finite glider guns, a 16-cell 180° reflector, eaters, memory latches and circuits (with Lean 4 proofs)

---

Hello all,

I'd like to share a collection of patterns in the 3D rule **S3-6/B6,8,11,12** (26-cell Moore neighbourhood), plus some small eaters in Carter Bays' rules **4555** and **5766**. All coordinates, a zero-dependency Python verifier, Lean 4 proofs and LRAT certificates are in this repository:

**[repository link to be added]**

**S3-6/B6,8,11,12**

* **Finite glider guns.** A 24-cell zero-debris 2×c/5 → 4×c/5 cross-multiplier, closed by two facing 180° reflectors, gives a twin-barrel gun firing c/5 ships along +z and −z. The original version has 84 cells; replacing the reflectors by the 16-cell reflector gives a **56-cell twin-barrel gun, p33**. Capping one barrel with the 4-cell eater gives a **60-cell single-barrel gun**. Moving the reflectors outward gives families with periods 33+10k and 76+20k without adding cells.
* **16-cell reusable 180° reflector** for the c/5 ship (down from 30 cells). A CaDiCaL SAT search shows that neither symmetric half admits a still-life completion of its touched core with 7 or fewer cells in the pad-2 box; the LRAT certificates are included and check with `lrat-check`. This is minimality within that per-half formulation, not a global minimality claim.
* **4-cell reusable eater** (a tetrahedron), which recovers in every phase of the c/5 ship.
* **1-bit memory.** A 32-cell cavity of two facing reflectors works as an SR latch in two ways: a gun-cavity latch whose SET state is a running p33 gun (read out non-destructively along ±z), and a silent shuttle latch that traps one ship (p124) and emits nothing while holding.
* **Logic.** A live gun-fed NOT gate, a p33 oscillator made of two single-barrel guns crossed at 90°, a 90° AND gate, and multi-stage circuits: a single-lane half-adder, a clocked D-latch, a NAND→FANOUT cascade and a gun-clocked NAND, all with zero debris.
* **Synthesis.** Two c/5 ships build the 4-cell eater; six c/5 ships build the 16-cell reflector.

**Bays rules**

* **Bays 4555 (S4-5/B5):** reusable glider eaters with **6 cells**, smaller than the previously known 16-cell eater (two symmetry classes).
* **Bays 5766 (S5-7/B6):** a reusable **7-cell** glider eater (a 2×2×2 cube minus one corner), which I believe is the first eater reported for this rule.

Each of these eaters was checked against 12 consecutive glider shots. I did not find a reusable reflector, splitter or gun in either Bays rule.

**Verification.** `python3 verify.py` re-simulates every pattern on an exact unbounded sparse grid (36 patterns plus 4 circuits). The Lean 4 development proves the ship, eater, reflector, gun, latch, synthesis, half-adder, D-latch, p46 oscillator and Bays eater statements; the finite simulations are discharged with `native_decide` on a simulator proved equivalent to the specification.

**Other rules.** A 24-cell p46 oscillator in S3-5/B6,8,11,12, and a few ships, oscillators, a replicator and a puffer in neighbouring rules, are included in the repository.

Comments, corrections and pointers to earlier discoveries I may have missed are very welcome.
