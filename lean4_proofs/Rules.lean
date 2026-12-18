import Life3D

/-!
# Rule-window invariance

If, along the trajectory of a pattern under a base rule `r`, every *surviving* live cell has
its neighbour count in `S_req`, every *dying* live cell in `S_forbid`, every *born* dead cell
in `B_req`, and every dead cell that *stays dead* in `B_forbid` (including the empty-space
count `0`), then every rule `r'` that contains `S_req`/`B_req` and avoids `S_forbid`/`B_forbid`
reproduces exactly the same trajectory.
-/

namespace Life3D

/-- One step of `p` under `r` uses only allowed counts. -/
def StepOK (r : Rule) (Sr Sf Br Bf : Nat → Bool) (p : Pattern) : Prop :=
  (∀ c ∈ candidates p, c ∈ p →
      (r.S (nbrCount p c) = true → Sr (nbrCount p c) = true) ∧
      (r.S (nbrCount p c) = false → Sf (nbrCount p c) = true)) ∧
  (∀ c ∈ candidates p, c ∉ p →
      (r.B (nbrCount p c) = true → Br (nbrCount p c) = true) ∧
      (r.B (nbrCount p c) = false → Bf (nbrCount p c) = true))

/-- `r'` respects the window `(Sr, Sf, Br, Bf)`. -/
structure WindowOK (r' : Rule) (Sr Sf Br Bf : Nat → Bool) : Prop where
  sReq : ∀ n, Sr n = true → r'.S n = true
  sForb : ∀ n, Sf n = true → r'.S n = false
  bReq : ∀ n, Br n = true → r'.B n = true
  bForb : ∀ n, Bf n = true → r'.B n = false

/-- All steps `0..T-1` of the trajectory of `p` under `r` use only allowed counts. -/
def TrajOK (r : Rule) (Sr Sf Br Bf : Nat → Bool) (p : Pattern) : Nat → Prop
  | 0 => True
  | T + 1 => StepOK r Sr Sf Br Bf p ∧ TrajOK r Sr Sf Br Bf (stepR r p) T

theorem stepR_eq_of_window {r r' : Rule} {Sr Sf Br Bf : Nat → Bool} {p : Pattern}
    (hw : WindowOK r' Sr Sf Br Bf) (hok : StepOK r Sr Sf Br Bf p) :
    Same (stepR r' p) (stepR r p) := by
  intro c
  obtain ⟨hs, hb⟩ := hok
  by_cases hc : c ∈ candidates p
  · simp only [stepR, List.mem_eraseDups, List.mem_filter, hc, true_and]
    by_cases hp : c ∈ p
    · simp only [aliveNext, List.contains_iff_mem, hp, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hs c hc hp
      cases hr : r.S (nbrCount p c)
      · have := hw.sForb _ (h2 hr); simp [this]
      · have := hw.sReq _ (h1 hr); simp [this]
    · simp only [aliveNext, List.contains_iff_mem, hp, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hb c hc hp
      cases hr : r.B (nbrCount p c)
      · have := hw.bForb _ (h2 hr); simp [this]
      · have := hw.bReq _ (h1 hr); simp [this]
  · -- outside the candidate region both rules leave the cell dead
    have hnp : c ∉ p := not_mem_of_not_candidate p c hc
    have hn0 : nbrCount p c = 0 := nbrCount_eq_zero_of_not_candidate p c hc
    have _hdead : ∀ s : Rule, c ∉ stepR s p := by
      intro s h; exact hc (List.mem_filter.mp (List.mem_eraseDups.mp h)).1
    constructor
    · intro h
      exfalso
      have hmem := (List.mem_filter.mp (List.mem_eraseDups.mp h))
      -- c is in candidates? no: candidates are rule-independent
      exact hc hmem.1
    · intro h; exact absurd h (_hdead r)


/-- **Rule-window invariance theorem.**  If the trajectory of `p` under the base rule `r`
only exercises the counts recorded in the window `(Sr, Sf, Br, Bf)`, then every rule `r'`
respecting that window produces exactly the same configuration as `r` at every tick `t ≤ T`. -/
theorem rule_window_invariance {r r' : Rule} {Sr Sf Br Bf : Nat → Bool}
    (hw : WindowOK r' Sr Sf Br Bf) :
    ∀ (T : Nat) (p : Pattern), TrajOK r Sr Sf Br Bf p T →
      ∀ t, t ≤ T → Same (stepN r' t p) (stepN r t p) := by
  intro T
  induction T with
  | zero =>
    intro p _ t ht
    have : t = 0 := Nat.le_zero.mp ht
    subst this
    exact Same.refl _
  | succ T ih =>
    intro p hok t ht
    obtain ⟨hstep, hrest⟩ := hok
    cases t with
    | zero => exact Same.refl _
    | succ t =>
      show Same (stepN r' t (stepR r' p)) (stepN r t (stepR r p))
      have h1 : Same (stepR r' p) (stepR r p) := stepR_eq_of_window hw hstep
      refine Same.trans (stepN_congr r' h1 t) ?_
      exact ih (stepR r p) hrest t (Nat.le_of_succ_le_succ ht)

end Life3D
