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

/-! ### Multi-period non-interference.

Over 2 and 3 full gun periods the gun core is restored exactly every 33 ticks, and the ships emitted
in earlier periods keep flying away undisturbed: the state is exactly the gun plus the fresh output
configuration together with the earlier outputs evolved for 33 (resp. 66) ticks. -/

/-- 56-cell twin-barrel gun, 2 periods: exactly the gun, the newly emitted pair, and the first
emitted pair evolved for 33 ticks (0 debris, no interference). -/
theorem gun_56cell_two_periods :
    sameB (steps 66 gun56) (gun56 ++ gun56Out ++ steps 33 gun56Out) = true := sameB_of_fast (by native_decide)

/-- 56-cell twin-barrel gun, 3 periods. -/
theorem gun_56cell_three_periods :
    sameB (steps 99 gun56) (gun56 ++ gun56Out ++ steps 33 gun56Out ++ steps 66 gun56Out) = true :=
  sameB_of_fast (by native_decide)

/-- 60-cell single-barrel gun, 2 periods. -/
theorem gun_60cell_two_periods :
    sameB (steps 66 gun60) (gun60 ++ gun60Out ++ steps 33 gun60Out) = true := sameB_of_fast (by native_decide)

/-- 60-cell single-barrel gun, 3 periods. -/
theorem gun_60cell_three_periods :
    sameB (steps 99 gun60) (gun60 ++ gun60Out ++ steps 33 gun60Out ++ steps 66 gun60Out) = true :=
  sameB_of_fast (by native_decide)

/-- The output pair of the 56-cell gun, evolved for 33 ticks (one gun period later). -/
def gun56Out_t33 : Pattern := [(6, 3, -13), (6, 3, 16), (6, 4, -13), (6, 4, 16), (7, 3, -14), (7, 3, -13), (7, 3, 16), (7, 3, 17), (7, 4, -14), (7, 4, -13), (7, 4, 16), (7, 4, 17), (8, 3, -14), (8, 3, -13), (8, 3, 16), (8, 3, 17), (8, 4, -14), (8, 4, -13), (8, 4, 16), (8, 4, 17), (9, 3, -13), (9, 3, 16), (9, 4, -13), (9, 4, 16)]

/-- The output pair of the 56-cell gun, evolved for 66 ticks. -/
def gun56Out_t66 : Pattern := [(6, 3, -20), (6, 3, -18), (6, 3, 21), (6, 3, 23), (6, 4, -20), (6, 4, -18), (6, 4, 21), (6, 4, 23), (7, 2, -19), (7, 2, 22), (7, 3, -20), (7, 3, 23), (7, 4, -20), (7, 4, 23), (7, 5, -19), (7, 5, 22), (8, 2, -19), (8, 2, 22), (8, 3, -20), (8, 3, 23), (8, 4, -20), (8, 4, 23), (8, 5, -19), (8, 5, 22), (9, 3, -20), (9, 3, -18), (9, 3, 21), (9, 3, 23), (9, 4, -20), (9, 4, -18), (9, 4, 21), (9, 4, 23)]

/-- The `+z` output ship of the 60-cell gun, evolved for 33 ticks. -/
def gun60Out_t33 : Pattern := [(6, 3, 22), (6, 4, 22), (7, 3, 22), (7, 3, 23), (7, 4, 22), (7, 4, 23), (8, 3, 22), (8, 3, 23), (8, 4, 22), (8, 4, 23), (9, 3, 22), (9, 4, 22)]

/-- The `+z` output ship of the 60-cell gun, evolved for 66 ticks. -/
def gun60Out_t66 : Pattern := [(6, 3, 27), (6, 3, 29), (6, 4, 27), (6, 4, 29), (7, 2, 28), (7, 3, 29), (7, 4, 29), (7, 5, 28), (8, 2, 28), (8, 3, 29), (8, 4, 29), (8, 5, 28), (9, 3, 27), (9, 3, 29), (9, 4, 27), (9, 4, 29)]

/-- The earlier outputs are exactly the recorded configurations, and each of them is still a pair of
`∓z`/`±z` `c/5` ships (56-cell gun) resp. a `+z` `c/5` ship (60-cell gun). -/
theorem gun_older_outputs_are_c5_ships :
    sameB (steps 33 gun56Out) gun56Out_t33 = true ∧
    sameB (steps 66 gun56Out) gun56Out_t66 = true ∧
    sameB (steps 5 (gun56Out_t33.filter fun c => c.2.2 < 0))
      (translate (0, 0, -1) (gun56Out_t33.filter fun c => c.2.2 < 0)) = true ∧
    sameB (steps 5 (gun56Out_t33.filter fun c => c.2.2 > 0))
      (translate (0, 0, 1) (gun56Out_t33.filter fun c => c.2.2 > 0)) = true ∧
    sameB (steps 5 (gun56Out_t66.filter fun c => c.2.2 < 0))
      (translate (0, 0, -1) (gun56Out_t66.filter fun c => c.2.2 < 0)) = true ∧
    sameB (steps 5 (gun56Out_t66.filter fun c => c.2.2 > 0))
      (translate (0, 0, 1) (gun56Out_t66.filter fun c => c.2.2 > 0)) = true ∧
    sameB (steps 33 gun60Out) gun60Out_t33 = true ∧
    sameB (steps 66 gun60Out) gun60Out_t66 = true ∧
    sameB (steps 5 gun60Out_t33) (translate (0, 0, 1) gun60Out_t33) = true ∧
    sameB (steps 5 gun60Out_t66) (translate (0, 0, 1) gun60Out_t66) = true := by
  have h : sameB (fastSteps 33 gun56Out) gun56Out_t33 = true ∧
    sameB (fastSteps 66 gun56Out) gun56Out_t66 = true ∧
    sameB (fastSteps 5 (gun56Out_t33.filter fun c => c.2.2 < 0))
      (translate (0, 0, -1) (gun56Out_t33.filter fun c => c.2.2 < 0)) = true ∧
    sameB (fastSteps 5 (gun56Out_t33.filter fun c => c.2.2 > 0))
      (translate (0, 0, 1) (gun56Out_t33.filter fun c => c.2.2 > 0)) = true ∧
    sameB (fastSteps 5 (gun56Out_t66.filter fun c => c.2.2 < 0))
      (translate (0, 0, -1) (gun56Out_t66.filter fun c => c.2.2 < 0)) = true ∧
    sameB (fastSteps 5 (gun56Out_t66.filter fun c => c.2.2 > 0))
      (translate (0, 0, 1) (gun56Out_t66.filter fun c => c.2.2 > 0)) = true ∧
    sameB (fastSteps 33 gun60Out) gun60Out_t33 = true ∧
    sameB (fastSteps 66 gun60Out) gun60Out_t66 = true ∧
    sameB (fastSteps 5 gun60Out_t33) (translate (0, 0, 1) gun60Out_t33) = true ∧
    sameB (fastSteps 5 gun60Out_t66) (translate (0, 0, 1) gun60Out_t66) = true := by native_decide
  exact ⟨sameB_of_fast h.1, sameB_of_fast h.2.1, sameB_of_fast h.2.2.1, sameB_of_fast h.2.2.2.1,
    sameB_of_fast h.2.2.2.2.1, sameB_of_fast h.2.2.2.2.2.1, sameB_of_fast h.2.2.2.2.2.2.1,
    sameB_of_fast h.2.2.2.2.2.2.2.1, sameB_of_fast h.2.2.2.2.2.2.2.2.1,
    sameB_of_fast h.2.2.2.2.2.2.2.2.2⟩
