import Patterns.Data
import Fast

/-! Other rules: record `P = 46` oscillator, and the new Bays eaters. -/

open Life3D Patterns

set_option maxRecDepth 100000

def ruleOsc : Rule := ⟨inList [3, 4, 5], inList [6, 8, 11, 12]⟩
def rule4555 : Rule := ⟨inList [4, 5], inList [5]⟩
def rule5766 : Rule := ⟨inList [5, 6, 7], inList [6]⟩

/-- The 24-cell oscillator in `S3–5/B6,8,11,12` returns to itself at `t = 46`. -/
theorem oscillator_24cell_p46_returns :
    sameB (stepN ruleOsc 46 osc46) osc46 = true := sameB_of_fastR (by native_decide)

/-- ... and at no earlier tick `1 ≤ t < 46`, so its period is exactly 46. -/
theorem oscillator_24cell_p46_minimal :
    (List.range 45).all (fun t => !sameB (stepN ruleOsc (t + 1) osc46) osc46) = true := by
  have key : ∀ t, sameB (fastStepN ruleOsc (t+1) osc46) osc46 = sameB (stepN ruleOsc (t+1) osc46) osc46 := by
    intro t
    apply Bool.eq_iff_iff.mpr
    rw [sameB_iff, sameB_iff]
    constructor
    · intro h c; rw [← fastStepN_same ruleOsc (t+1) osc46 c]; exact h c
    · intro h c; rw [fastStepN_same ruleOsc (t+1) osc46 c]; exact h c
  have hf : (List.range 45).all (fun t => !sameB (fastStepN ruleOsc (t + 1) osc46) osc46) = true := by
    native_decide
  rw [List.all_eq_true] at hf ⊢
  intro t ht
  rw [← key t]
  exact hf t ht

theorem bays4555_eater6a_still : sameB (stepR rule4555 bays4555a_eater) bays4555a_eater = true := sameB_stepR_of_fastR (by native_decide)
theorem bays4555_eater6a_eats :
    sameB (stepN rule4555 6 (bays4555a_eater ++ bays4555a_glider)) bays4555a_eater = true := sameB_of_fastR (by native_decide)
theorem bays4555_eater6b_still : sameB (stepR rule4555 bays4555b_eater) bays4555b_eater = true := sameB_stepR_of_fastR (by native_decide)
theorem bays4555_eater6b_eats :
    sameB (stepN rule4555 6 (bays4555b_eater ++ bays4555b_glider)) bays4555b_eater = true := sameB_of_fastR (by native_decide)
theorem bays5766_eater7_still : sameB (stepR rule5766 bays5766_eater) bays5766_eater = true := sameB_stepR_of_fastR (by native_decide)
theorem bays5766_eater7_eats :
    sameB (stepN rule5766 6 (bays5766_eater ++ bays5766_glider)) bays5766_eater = true := sameB_of_fastR (by native_decide)
