import Patterns.Data
import Fast

/-! 32-cell gun-cavity SR latch (architecture B). -/

open Life3D Patterns

set_option maxRecDepth 100000

/-- `HOLD 0`: the dormant 32-cell cavity is a still life. -/
theorem sr_latch_hold0 : sameB (step cavity32) cavity32 = true := sameB_step_of_fast (by native_decide)

/-- `SET 0 → 1`: the cavity plus the two-ship SET pulse becomes exactly the live 56-cell gun
(phase 5) at `t = 45`. -/
theorem sr_latch_set : sameB (steps 45 (cavity32 ++ setPulse)) setResult = true := sameB_of_fast (by native_decide)

theorem setResult_is_gun : sameB setResult (steps 5 (translate (0, 0, 9) gun56)) = true := by
  have h : sameB (steps 5 (translate (0, 0, 9) gun56)) setResult = true := sameB_of_fast (by native_decide)
  rw [sameB_iff] at h ⊢; exact fun c => (h c).symm

/-- `HOLD 1`: the live STATE-1 gun core advances 33 ticks to itself plus two emitted ships. -/
theorem sr_latch_hold1 : sameB (steps 33 gunCore1) gunCore33 = true := sameB_of_fast (by native_decide)

theorem sr_latch_hold1_core_intact : gunCore1.all (steps 33 gunCore1).contains = true := by
  have h := all_contains_of_same (l := gunCore1) (show Same (steps 33 gunCore1) (fastSteps 33 gunCore1) from fun c => (fastSteps_same 33 gunCore1 c).symm)
  rw [h]
  native_decide

/-- `RESET 1 → 0`: the STATE-1 gun core plus one `+y` `c/5` ship becomes exactly the 32-cell
cavity plus the two already-emitted `±z` ships at `t = 60` (0 debris). -/
theorem sr_latch_reset :
    sameB (steps 60 (gunCore1 ++ resetShip)) (cavity32Reset ++ resetEscaping) = true := sameB_of_fast (by native_decide)

theorem reset_cavity_is_cavity32 :
    sameB cavity32Reset (translate (0, 7, -9) cavity32) = true := sameB_of_fast0 (by native_decide)
