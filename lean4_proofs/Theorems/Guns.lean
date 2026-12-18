import Patterns.Data
import Fast

/-! Guns: 56-cell twin-barrel `P = 33` gun and 60-cell single-barrel `P = 33` gun. -/

open Life3D Patterns

set_option maxRecDepth 100000

/-- **`gun_56cell_p33_emits`**: after 33 ticks the 56-cell twin-barrel gun is exactly restored
and two 12-cell `c/5` ships have been emitted, one along `-z` and one along `+z` (0 debris). -/
theorem gun_56cell_p33_emits : sameB (steps 33 gun56) (gun56 ++ gun56Out) = true := sameB_of_fast (by native_decide)

theorem gun_56cell_emitted_are_c5_ships :
    sameB (steps 5 (gun56Out.filter fun c => c.2.2 < 0))
      (translate (0, 0, -1) (gun56Out.filter fun c => c.2.2 < 0)) = true ∧
    sameB (steps 5 (gun56Out.filter fun c => c.2.2 > 0))
      (translate (0, 0, 1) (gun56Out.filter fun c => c.2.2 > 0)) = true := by
  have h : sameB (fastSteps 5 (gun56Out.filter fun c => c.2.2 < 0))
      (translate (0, 0, -1) (gun56Out.filter fun c => c.2.2 < 0)) = true ∧
    sameB (fastSteps 5 (gun56Out.filter fun c => c.2.2 > 0))
      (translate (0, 0, 1) (gun56Out.filter fun c => c.2.2 > 0)) = true := by native_decide
  exact ⟨sameB_of_fast h.1, sameB_of_fast h.2⟩

/-- The 60-cell single-barrel gun emits exactly one `+z` `c/5` ship every 33 ticks and
restores itself exactly (the `-z` barrel is absorbed by the 4-cell eater). -/
theorem gun_60cell_single_barrel_p33_emits :
    sameB (steps 33 gun60) (gun60 ++ gun60Out) = true := sameB_of_fast (by native_decide)

theorem gun_60cell_emitted_is_plus_z_ship :
    sameB (steps 5 gun60Out) (translate (0, 0, 1) gun60Out) = true := sameB_of_fast (by native_decide)
