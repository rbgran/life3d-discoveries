import Patterns.Data
import Fast
import Rules

/-! Core theorems: `c/5` ship, 4-cell eater, 16-cell reflector. -/

open Life3D Patterns

set_option maxRecDepth 100000

/-- The 12-cell `c/5` ship advances by exactly `(1, 0, 0)` in 5 ticks. -/
theorem ship_c5_period : sameB (steps 5 ship) (translate (1, 0, 0) ship) = true := sameB_of_fast (by native_decide)

theorem translate_translate (v w : Cell) (p : Pattern) :
    translate v (translate w p) = translate (add v w) p := by
  simp [translate, List.map_map, Function.comp_def, add, Int.add_assoc]

/-- **`ship_c5_translates`**: for every `k`, after `5k` ticks the ship has moved exactly `(k, 0, 0)`. -/
theorem ship_c5_translates (k : Nat) :
    Same (steps (5 * k) ship) (translate (Int.ofNat k, 0, 0) ship) := by
  induction k with
  | zero => exact Same.refl _
  | succ k ih =>
    have hper : Same (steps 5 ship) (translate (1, 0, 0) ship) := (sameB_iff _ _).mp ship_c5_period
    have hk : 5 * (k + 1) = 5 * k + 5 := by omega
    rw [hk, steps, stepN_add]
    show Same (stepN ruleOurs 5 (stepN ruleOurs (5 * k) ship)) _
    refine Same.trans (stepN_congr ruleOurs ih 5) ?_
    refine Same.trans (stepN_translate ruleOurs (Int.ofNat k, 0, 0) 5 ship) ?_
    refine Same.trans (translate_congr _ hper) ?_
    rw [translate_translate]
    have e : add (Int.ofNat k, 0, 0) (1, 0, 0) = (Int.ofNat (k + 1), 0, 0) := by
      simp [add]
    rw [e]
    exact Same.refl _

/-- The 4-cell tetrahedron is a still life. -/
theorem eater_4cell_still : sameB (step eater) eater = true := sameB_step_of_fast (by native_decide)

/-- The eater absorbs the incoming `c/5` ship in each of its 5 phases and returns exactly to
the 4-cell tetrahedron (0 debris). Recovery times: 67, 66, 65, 64, 63 ticks. -/
theorem eater_eats_phase0 : sameB (steps 67 (eater ++ shipPhase0)) eater = true := sameB_of_fast (by native_decide)
theorem eater_eats_phase1 : sameB (steps 66 (eater ++ shipPhase1)) eater = true := sameB_of_fast (by native_decide)
theorem eater_eats_phase2 : sameB (steps 65 (eater ++ shipPhase2)) eater = true := sameB_of_fast (by native_decide)
theorem eater_eats_phase3 : sameB (steps 64 (eater ++ shipPhase3)) eater = true := sameB_of_fast (by native_decide)
theorem eater_eats_phase4 : sameB (steps 63 (eater ++ shipPhase4)) eater = true := sameB_of_fast (by native_decide)

theorem eater_eats_all_5_phases :
    sameB (steps 67 (eater ++ shipPhase0)) eater = true ∧
    sameB (steps 66 (eater ++ shipPhase1)) eater = true ∧
    sameB (steps 65 (eater ++ shipPhase2)) eater = true ∧
    sameB (steps 64 (eater ++ shipPhase3)) eater = true ∧
    sameB (steps 63 (eater ++ shipPhase4)) eater = true :=
  ⟨eater_eats_phase0, eater_eats_phase1, eater_eats_phase2, eater_eats_phase3, eater_eats_phase4⟩

/-- The 16-cell reflector is a still life. -/
theorem reflector_16cell_still : sameB (step reflector) reflector = true := sameB_step_of_fast (by native_decide)

/-- **`reflector_16cell_reflects`**: at `t = 91` the reflector is restored exactly and the only
remaining cells are `reflOut`, a 12-cell `c/5` ship travelling `-x` on the same lane. -/
theorem reflector_16cell_reflects :
    sameB (steps 91 (reflector ++ reflShip)) (reflector ++ reflOut) = true := sameB_of_fast (by native_decide)

theorem reflOut_is_minus_x_ship : sameB (steps 5 reflOut) (translate (-1, 0, 0) reflOut) = true := sameB_of_fast (by native_decide)
