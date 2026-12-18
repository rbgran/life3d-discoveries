import Patterns.Data
import Fast

/-! Syntheses from colliding `c/5` ships. -/

open Life3D Patterns

set_option maxRecDepth 100000

/-- Two head-on `c/5` ships in empty space settle at `t = 67` into the exact 4-cell
tetrahedron eater, with 0 debris. -/
theorem eater_2glider_synth : sameB (steps 67 (synthA ++ synthB)) synthResult = true := sameB_of_fast (by native_decide)

/-- Six `c/5` ships in empty space settle at `t = 113` into the exact 16-cell reflector,
and it stays there (checked at `t = 114..117`). -/
theorem reflector_6glider_synth :
    sameB (steps 113 (sixShip0 ++ sixShip1 ++ sixShip2 ++ sixShip3 ++ sixShip4 ++ sixShip5))
      sixTarget = true ∧
    sameB (step sixTarget) sixTarget = true := by
  have h : sameB (fastSteps 113 (sixShip0 ++ sixShip1 ++ sixShip2 ++ sixShip3 ++ sixShip4 ++ sixShip5))
      sixTarget = true ∧
    sameB (fastSteps 1 sixTarget) sixTarget = true := by native_decide
  exact ⟨sameB_of_fast h.1, sameB_step_of_fast h.2⟩

/-! ### The synthesis inputs are isolated `c/5` ships at `t = 0`. -/

/-- `synthA` is a `+x` `c/5` ship: it advances by `(1, 0, 0)` in 5 ticks. -/
theorem synthA_is_plus_x_c5_ship : sameB (steps 5 synthA) (translate (1, 0, 0) synthA) = true :=
  sameB_of_fast (by native_decide)

/-- `synthB` is a `-x` `c/5` ship: it advances by `(-1, 0, 0)` in 5 ticks. -/
theorem synthB_is_minus_x_c5_ship : sameB (steps 5 synthB) (translate (-1, 0, 0) synthB) = true :=
  sameB_of_fast (by native_decide)

/-- The two synthesis ships are disjoint and separated (Chebyshev distance `≥ 3`, so neither is in
the other's Moore neighbourhood and they cannot interact on the first tick). -/
theorem synth_inputs_isolated :
    synthA.all (fun c => !synthB.contains c) = true ∧
    synthA.all (fun a => synthB.all fun b =>
      3 ≤ (a.1 - b.1).natAbs ∨ 3 ≤ (a.2.1 - b.2.1).natAbs ∨ 3 ≤ (a.2.2 - b.2.2).natAbs) = true := by
  native_decide

theorem sixShip0_is_c5_ship : sameB (steps 5 sixShip0) (translate (0, 0, 1) sixShip0) = true :=
  sameB_of_fast (by native_decide)
theorem sixShip1_is_c5_ship : sameB (steps 5 sixShip1) (translate (0, 0, -1) sixShip1) = true :=
  sameB_of_fast (by native_decide)
theorem sixShip2_is_c5_ship : sameB (steps 5 sixShip2) (translate (-1, 0, 0) sixShip2) = true :=
  sameB_of_fast (by native_decide)
theorem sixShip3_is_c5_ship : sameB (steps 5 sixShip3) (translate (1, 0, 0) sixShip3) = true :=
  sameB_of_fast (by native_decide)
theorem sixShip4_is_c5_ship : sameB (steps 5 sixShip4) (translate (-1, 0, 0) sixShip4) = true :=
  sameB_of_fast (by native_decide)
theorem sixShip5_is_c5_ship : sameB (steps 5 sixShip5) (translate (1, 0, 0) sixShip5) = true :=
  sameB_of_fast (by native_decide)

/-- All six synthesis inputs are `c/5` ships (two of them in the 16-cell phase). -/
theorem sixShip_inputs_are_c5_ships :
    sameB (steps 5 sixShip0) (translate (0, 0, 1) sixShip0) = true ∧
    sameB (steps 5 sixShip1) (translate (0, 0, -1) sixShip1) = true ∧
    sameB (steps 5 sixShip2) (translate (-1, 0, 0) sixShip2) = true ∧
    sameB (steps 5 sixShip3) (translate (1, 0, 0) sixShip3) = true ∧
    sameB (steps 5 sixShip4) (translate (-1, 0, 0) sixShip4) = true ∧
    sameB (steps 5 sixShip5) (translate (1, 0, 0) sixShip5) = true :=
  ⟨sixShip0_is_c5_ship, sixShip1_is_c5_ship, sixShip2_is_c5_ship, sixShip3_is_c5_ship,
   sixShip4_is_c5_ship, sixShip5_is_c5_ship⟩

/-- The six ships are pairwise separated at `t = 0`: any two cells from different ships have
Chebyshev distance `≥ 3` (so the six ships are isolated from one another). -/
theorem sixShip_inputs_isolated :
    ([sixShip0, sixShip1, sixShip2, sixShip3, sixShip4, sixShip5].zipIdx.all fun (p, i) =>
      ([sixShip0, sixShip1, sixShip2, sixShip3, sixShip4, sixShip5].zipIdx.all fun (q, j) =>
        i == j || p.all (fun a => q.all fun b =>
          3 ≤ (a.1 - b.1).natAbs ∨ 3 ≤ (a.2.1 - b.2.1).natAbs ∨ 3 ≤ (a.2.2 - b.2.2).natAbs))) = true := by
  native_decide
