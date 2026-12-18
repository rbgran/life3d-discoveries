import Patterns.Data
import Fast

/-! Single-lane 3D half-adder and clocked 1-bit D-latch (silent shuttle). -/

open Life3D Patterns

set_option maxRecDepth 100000

def haBase : Pattern := ha_CLK_Q ++ ha_CLK_P ++ ha_CLK_SUM ++ ha_eater_notQ ++ ha_eater_notP

theorem half_adder_row00 : sameB (steps 1400 haBase) ha_out00 = true := sameB_of_fast (by native_decide)
theorem half_adder_row01 : sameB (steps 1400 (haBase ++ ha_B)) ha_out01 = true := sameB_of_fast (by native_decide)
theorem half_adder_row10 : sameB (steps 1400 (haBase ++ ha_A)) ha_out10 = true := sameB_of_fast (by native_decide)
theorem half_adder_row11 : sameB (steps 1400 (haBase ++ ha_A ++ ha_B)) ha_out11 = true := sameB_of_fast (by native_decide)

/-- **`half_adder_truth_table`**: all 4 rows of the single-lane half-adder reach the recorded
output configurations at `t = 1400`. -/
theorem half_adder_truth_table :
    sameB (steps 1400 haBase) ha_out00 = true ∧
    sameB (steps 1400 (haBase ++ ha_B)) ha_out01 = true ∧
    sameB (steps 1400 (haBase ++ ha_A)) ha_out10 = true ∧
    sameB (steps 1400 (haBase ++ ha_A ++ ha_B)) ha_out11 = true :=
  ⟨half_adder_row00, half_adder_row01, half_adder_row10, half_adder_row11⟩

def dlStatics : Pattern := dl_eater_reset ++ dl_eater_wset
def dlClock : Pattern := dl_W_RESET ++ dl_W_SET

theorem dlatch_write_0_0 :
    sameB (steps 650 (dl_cavity_state0 ++ dlStatics ++ dlClock)) dl_out00 = true := sameB_of_fast (by native_decide)
theorem dlatch_write_0_1 :
    sameB (steps 650 (dl_cavity_state0 ++ dlStatics ++ dlClock ++ dl_DATA)) dl_out01 = true := sameB_of_fast (by native_decide)
theorem dlatch_write_1_0 :
    sameB (steps 650 (dl_cavity_state1_x4 ++ dlStatics ++ dlClock)) dl_out10 = true := sameB_of_fast (by native_decide)
theorem dlatch_write_1_1 :
    sameB (steps 650 (dl_cavity_state1_x4 ++ dlStatics ++ dlClock ++ dl_DATA)) dl_out11 = true := sameB_of_fast (by native_decide)

/-- Writing `D = 0` returns exactly the 40-cell static STATE 0, from either `Q`. -/
theorem dlatch_d0_is_state0 :
    sameB dl_out00 dl_static0 = true ∧ sameB dl_out10 dl_static0 = true := by
  have h : sameB dl_out00 dl_static0 = true ∧ sameB dl_out10 dl_static0 = true := by native_decide
  exact h

/-- Writing `D = 1` leaves the same `P = 124` periodic STATE 1, from either `Q`. -/
theorem dlatch_d1_is_periodic_state1 :
    sameB dl_out01 dl_out11 = true ∧ sameB (steps 124 dl_out01) dl_out01 = true := by
  have h : sameB dl_out01 dl_out11 = true ∧ sameB (fastSteps 124 dl_out01) dl_out01 = true := by native_decide
  exact ⟨h.1, sameB_of_fast h.2⟩

theorem dlatch_hold0 : sameB (step dl_static0) dl_static0 = true := sameB_step_of_fast (by native_decide)

/-! ### Output characterization of the single-lane half-adder.

The recorded outputs are not just opaque configurations: `ha_out00` is exactly the two static
4-cell eaters, `ha_out01` and `ha_out10` are the *same* configuration (single-lane SUM: the two
single-input rows emit on one common lane), and the SUM / CARRY outputs are genuine `c/5` ships. -/

/-- The two static 4-cell output eaters of the half-adder (8 cells). -/
def haEaters : Pattern := ha_eater_notQ ++ ha_eater_notP

theorem haEaters_still : sameB (step haEaters) haEaters = true := sameB_step_of_fast (by native_decide)

/-- `(A, B) = (0, 0)`: the output is purely the two static eaters (SUM = 0, CARRY = 0). -/
theorem ha_out00_is_static_eaters : sameB ha_out00 haEaters = true := by
  have h : sameB ha_out00 haEaters = true := by native_decide
  exact h

/-- Single-lane SUM: the `(0, 1)` and `(1, 0)` rows produce literally the same output. -/
theorem ha_out01_eq_ha_out10 : sameB ha_out01 ha_out10 = true := by
  have h : sameB ha_out01 ha_out10 = true := by native_decide
  exact h

/-- The SUM output (rows `01` and `10`) is the two static eaters plus one `+x` `c/5` ship. -/
theorem ha_out01_sum_is_plus_x_ship :
    sameB (ha_out01.filter fun c => c ∈ haEaters) haEaters = true ∧
    sameB (steps 5 (ha_out01.filter fun c => c ∉ haEaters))
      (translate (1, 0, 0) (ha_out01.filter fun c => c ∉ haEaters)) = true ∧
    (ha_out01.filter fun c => c ∉ haEaters).length = 16 := by
  have h : sameB (ha_out01.filter fun c => c ∈ haEaters) haEaters = true ∧
    sameB (fastSteps 5 (ha_out01.filter fun c => c ∉ haEaters))
      (translate (1, 0, 0) (ha_out01.filter fun c => c ∉ haEaters)) = true ∧
    (ha_out01.filter fun c => c ∉ haEaters).length = 16 := by native_decide
  exact ⟨h.1, sameB_of_fast h.2.1, h.2.2⟩

/-- The CARRY output (row `11`) is the two static eaters plus one `-z` `c/5` ship, and no SUM ship. -/
theorem ha_out11_carry_is_minus_z_ship :
    sameB (ha_out11.filter fun c => c ∈ haEaters) haEaters = true ∧
    sameB (steps 5 (ha_out11.filter fun c => c ∉ haEaters))
      (translate (0, 0, -1) (ha_out11.filter fun c => c ∉ haEaters)) = true ∧
    (ha_out11.filter fun c => c ∉ haEaters).length = 12 := by
  have h : sameB (ha_out11.filter fun c => c ∈ haEaters) haEaters = true ∧
    sameB (fastSteps 5 (ha_out11.filter fun c => c ∉ haEaters))
      (translate (0, 0, -1) (ha_out11.filter fun c => c ∉ haEaters)) = true ∧
    (ha_out11.filter fun c => c ∉ haEaters).length = 12 := by native_decide
  exact ⟨h.1, sameB_of_fast h.2.1, h.2.2⟩

/-- All output-characterization facts together. -/
theorem half_adder_output_characterization :
    sameB ha_out00 haEaters = true ∧
    sameB (step haEaters) haEaters = true ∧
    sameB ha_out01 ha_out10 = true :=
  ⟨ha_out00_is_static_eaters, haEaters_still, ha_out01_eq_ha_out10⟩
