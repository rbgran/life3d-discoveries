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
