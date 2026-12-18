/-!
# Life3D — exact 3D Moore outer-totalistic cellular automaton on finite patterns

* A **cell** is a point of `ℤ³`, represented as `Int × Int × Int`.
* A **pattern** is a `List Cell`.  It denotes the *set* of live cells
  `⟦p⟧ = { c | c ∈ p }`; order and duplicates carry no meaning, so two patterns
  are "the same configuration" when `Same p q := ∀ c, c ∈ p ↔ c ∈ q`.
* A **rule** is a pair of tables `S B : Nat → Bool` on the 26-neighbour count.

The transition function is the textbook one: a live cell survives iff its number of
live neighbours is in `S`, a dead cell is born iff that number is in `B`.
-/

namespace Life3D

abbrev Cell := Int × Int × Int
abbrev Pattern := List Cell

/-- The 26 Moore offsets `{-1,0,1}³ \ {(0,0,0)}`. -/
def offsets : List Cell :=
  ([-1, 0, 1] : List Int).flatMap fun dx =>
  ([-1, 0, 1] : List Int).flatMap fun dy =>
  ([-1, 0, 1] : List Int).filterMap fun dz =>
    if dx = 0 ∧ dy = 0 ∧ dz = 0 then none else some (dx, dy, dz)

def add (a b : Cell) : Cell := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- The 26-neighbour Moore count `n(c) = |{ d ∈ offsets | c + d ∈ p }|`. -/
def nbrCount (p : Pattern) (c : Cell) : Nat :=
  offsets.countP fun d => p.contains (add c d)

/-- All cells that can possibly be alive next: the live cells and their 26-neighbourhoods. -/
def candidates (p : Pattern) : Pattern :=
  p.flatMap fun c => c :: offsets.map (add c)

/-- An outer-totalistic rule `S/B`. -/
structure Rule where
  S : Nat → Bool
  B : Nat → Bool

/-- The rule table applied to one cell. -/
def aliveNext (r : Rule) (p : Pattern) (c : Cell) : Bool :=
  if p.contains c then r.S (nbrCount p c) else r.B (nbrCount p c)

/-- One generation of rule `r`. -/
def stepR (r : Rule) (p : Pattern) : Pattern :=
  ((candidates p).filter (aliveNext r p)).eraseDups

/-- `n` generations of rule `r`. -/
def stepN (r : Rule) : Nat → Pattern → Pattern
  | 0, p => p
  | n + 1, p => stepN r n (stepR r p)

def translate (v : Cell) (p : Pattern) : Pattern := p.map (add v)

/-- Two patterns describe the same set of live cells. -/
def Same (p q : Pattern) : Prop := ∀ c, c ∈ p ↔ c ∈ q

/-- Boolean test for `Same`. -/
def sameB (p q : Pattern) : Bool := p.all q.contains && q.all p.contains

/-! ## Our rule `S3–6/B6,8,11,12`. -/
def inList (l : List Nat) (n : Nat) : Bool := l.contains n

def ruleOurs : Rule := ⟨inList [3, 4, 5, 6], inList [6, 8, 11, 12]⟩

def step (p : Pattern) : Pattern := stepR ruleOurs p
def steps (n : Nat) (p : Pattern) : Pattern := stepN ruleOurs n p

/-! ## Specification lemmas (kernel proofs). -/

theorem offsets_length : offsets.length = 26 := by decide

theorem mem_offsets_iff (d : Cell) :
    d ∈ offsets ↔ (d.1 = -1 ∨ d.1 = 0 ∨ d.1 = 1) ∧ (d.2.1 = -1 ∨ d.2.1 = 0 ∨ d.2.1 = 1) ∧
      (d.2.2 = -1 ∨ d.2.2 = 0 ∨ d.2.2 = 1) ∧ d ≠ (0, 0, 0) := by
  obtain ⟨dx, dy, dz⟩ := d
  simp only [offsets, List.mem_flatMap, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, h⟩
    split at h
    · cases h
    · rename_i hne; cases h
      refine ⟨ha, hb, hc, ?_⟩
      simp only [ne_eq, Prod.mk.injEq, not_and]
      intro h1 h2 h3; exact hne ⟨h1, h2, h3⟩
  · rintro ⟨ha, hb, hc, hne⟩
    refine ⟨dx, ha, dy, hb, dz, hc, ?_⟩
    have : ¬ (dx = 0 ∧ dy = 0 ∧ dz = 0) := fun h => hne (by simp [h.1, h.2.1, h.2.2])
    simp [this]

/-- `nbrCount` counts exactly the live Moore neighbours. -/
theorem nbrCount_eq (p : Pattern) (c : Cell) :
    nbrCount p c = (offsets.filter fun d => p.contains (add c d)).length := by
  simp [nbrCount, List.countP_eq_length_filter]

theorem mem_candidates (p : Pattern) (c : Cell) :
    c ∈ candidates p ↔ ∃ a ∈ p, c = a ∨ ∃ d ∈ offsets, c = add a d := by
  simp only [candidates, List.mem_flatMap, List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨a, ha, h | ⟨d, hd, h⟩⟩
    · exact ⟨a, ha, Or.inl h⟩
    · exact ⟨a, ha, Or.inr ⟨d, hd, h.symm⟩⟩
  · rintro ⟨a, ha, h | ⟨d, hd, h⟩⟩
    · exact ⟨a, ha, Or.inl h⟩
    · exact ⟨a, ha, Or.inr ⟨d, hd, h.symm⟩⟩

/-- **Specification of the transition function.**  `c` is alive next iff it is a live cell or
adjacent to one, and the outer-totalistic rule holds for it. -/
theorem mem_stepR (r : Rule) (p : Pattern) (c : Cell) :
    c ∈ stepR r p ↔ c ∈ candidates p ∧
      (if c ∈ p then r.S (nbrCount p c) = true else r.B (nbrCount p c) = true) := by
  simp only [stepR, List.mem_eraseDups, List.mem_filter, aliveNext, List.contains_iff_mem]
  by_cases h : c ∈ p <;> simp [h]

theorem stepN_succ_right (r : Rule) (n : Nat) (p : Pattern) :
    stepN r (n + 1) p = stepR r (stepN r n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ih _

theorem stepN_add (r : Rule) (m n : Nat) (p : Pattern) :
    stepN r (m + n) p = stepN r n (stepN r m p) := by
  induction m generalizing p with
  | zero => simp [stepN]
  | succ m ih => rw [Nat.succ_add]; simp only [stepN]; exact ih _

/-! ## Congruence and translation invariance. -/

theorem Same.refl (p : Pattern) : Same p p := fun _ => Iff.rfl
theorem Same.trans {p q s : Pattern} (h1 : Same p q) (h2 : Same q s) : Same p s :=
  fun c => (h1 c).trans (h2 c)

theorem mem_congr {p q : Pattern} (h : Same p q) (c : Cell) : (c ∈ p) = (c ∈ q) :=
  propext (h c)

theorem nbrCount_congr {p q : Pattern} (h : Same p q) (c : Cell) : nbrCount p c = nbrCount q c := by
  simp only [nbrCount, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro d _
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  exact h _

theorem aliveNext_congr (r : Rule) {p q : Pattern} (h : Same p q) (c : Cell) :
    aliveNext r p c = aliveNext r q c := by
  unfold aliveNext
  rw [nbrCount_congr h]
  simp only [List.contains_iff_mem, mem_congr h]

theorem candidates_congr {p q : Pattern} (h : Same p q) : Same (candidates p) (candidates q) := by
  intro c
  simp only [mem_candidates]
  constructor
  · rintro ⟨a, ha, hr⟩; exact ⟨a, (h a).mp ha, hr⟩
  · rintro ⟨a, ha, hr⟩; exact ⟨a, (h a).mpr ha, hr⟩

theorem stepR_congr (r : Rule) {p q : Pattern} (h : Same p q) : Same (stepR r p) (stepR r q) := by
  intro c
  simp only [stepR, List.mem_eraseDups, List.mem_filter, (candidates_congr h c), aliveNext_congr r h c]

theorem stepN_congr (r : Rule) {p q : Pattern} (h : Same p q) (n : Nat) :
    Same (stepN r n p) (stepN r n q) := by
  induction n generalizing p q with
  | zero => exact h
  | succ n ih => exact ih (stepR_congr r h)

theorem add_assoc' (a b c : Cell) : add (add a b) c = add a (add b c) := by
  simp [add, Int.add_assoc]

theorem add_comm' (a b : Cell) : add a b = add b a := by
  simp [add, Int.add_comm]

theorem add_left_cancel' (v : Cell) {a b : Cell} (h : add v a = add v b) : a = b := by
  obtain ⟨x, y, z⟩ := v; obtain ⟨x1, y1, z1⟩ := a; obtain ⟨x2, y2, z2⟩ := b
  simp only [add, Prod.mk.injEq] at h ⊢; omega

theorem mem_translate (v : Cell) (p : Pattern) (c : Cell) :
    add v c ∈ translate v p ↔ c ∈ p := by
  simp only [translate, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩; rwa [← add_left_cancel' v h]
  · intro h; exact ⟨c, h, rfl⟩

theorem contains_translate (v : Cell) (p : Pattern) (c : Cell) :
    (translate v p).contains (add v c) = p.contains c := by
  exact Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem, mem_translate])

theorem nbrCount_translate (v : Cell) (p : Pattern) (c : Cell) :
    nbrCount (translate v p) (add v c) = nbrCount p c := by
  simp only [nbrCount]
  congr 1
  funext d
  have e : add (add v c) d = add v (add c d) := add_assoc' v c d
  rw [e, contains_translate]

theorem aliveNext_translate (r : Rule) (v : Cell) (p : Pattern) (c : Cell) :
    aliveNext r (translate v p) (add v c) = aliveNext r p c := by
  unfold aliveNext
  rw [nbrCount_translate, contains_translate]

theorem neg_mem_offsets {d : Cell} (hd : d ∈ offsets) : (-d.1, -d.2.1, -d.2.2) ∈ offsets := by
  rw [mem_offsets_iff] at hd ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hd
  obtain ⟨x, y, z⟩ := d
  simp only at h1 h2 h3 h4 ⊢
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro h; apply h4; simp only [Prod.mk.injEq] at h ⊢; omega

theorem add_neg_cancel' (c d : Cell) : add (add c d) (-d.1, -d.2.1, -d.2.2) = c := by
  obtain ⟨x, y, z⟩ := c; obtain ⟨x1, y1, z1⟩ := d
  simp only [add, Prod.mk.injEq]; omega

/-- A cell outside the candidate region has no live neighbours. -/
theorem nbrCount_eq_zero_of_not_candidate (p : Pattern) (c : Cell) (hc : c ∉ candidates p) :
    nbrCount p c = 0 := by
  rw [nbrCount, List.countP_eq_zero]
  intro d hd hcon
  apply hc
  rw [mem_candidates]
  have hmem : add c d ∈ p := by simpa using hcon
  exact ⟨add c d, hmem, Or.inr ⟨_, neg_mem_offsets hd, (add_neg_cancel' c d).symm⟩⟩

theorem not_mem_of_not_candidate (p : Pattern) (c : Cell) (hc : c ∉ candidates p) : c ∉ p := by
  intro h; exact hc ((mem_candidates p c).mpr ⟨c, h, Or.inl rfl⟩)

theorem candidates_translate (v : Cell) (p : Pattern) (c : Cell) :
    add v c ∈ candidates (translate v p) ↔ c ∈ candidates p := by
  simp only [mem_candidates]
  constructor
  · rintro ⟨a, ha, hr⟩
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    refine ⟨a0, ha0, ?_⟩
    rcases hr with h | ⟨d, hd, h⟩
    · left; exact add_left_cancel' v h
    · right; exact ⟨d, hd, add_left_cancel' v (by rw [← add_assoc']; exact h)⟩
  · rintro ⟨a, ha, hr⟩
    refine ⟨add v a, (mem_translate v p a).mpr ha, ?_⟩
    rcases hr with h | ⟨d, hd, h⟩
    · left; rw [h]
    · right; exact ⟨d, hd, by rw [h, add_assoc']⟩

/-- Every cell is `v + c'` for some `c'`. -/
theorem exists_add_left (v c : Cell) : ∃ c', c = add v c' :=
  by
  refine ⟨(c.1 - v.1, c.2.1 - v.2.1, c.2.2 - v.2.2), ?_⟩
  obtain ⟨x, y, z⟩ := c; obtain ⟨x1, y1, z1⟩ := v
  simp only [add, Prod.mk.injEq]; omega

/-- **Translation invariance of the dynamics.** -/
theorem stepR_translate (r : Rule) (v : Cell) (p : Pattern) :
    Same (stepR r (translate v p)) (translate v (stepR r p)) := by
  intro c
  obtain ⟨c', rfl⟩ := exists_add_left v c
  simp only [stepR, List.mem_eraseDups, List.mem_filter, translate, List.mem_map]
  have ht : aliveNext r (List.map (add v) p) (add v c') = aliveNext r p c' := aliveNext_translate r v p c'
  constructor
  · rintro ⟨hc, hr⟩
    refine ⟨c', ⟨(candidates_translate v p c').mp hc, ?_⟩, rfl⟩
    rwa [ht] at hr
  · rintro ⟨a, ⟨ha, hr⟩, heq⟩
    have : a = c' := add_left_cancel' v heq
    subst this
    have ht' : aliveNext r (List.map (add v) p) (add v a) = aliveNext r p a := aliveNext_translate r v p a
    exact ⟨(candidates_translate v p a).mpr ha, by rw [ht']; exact hr⟩

theorem translate_congr (v : Cell) {p q : Pattern} (h : Same p q) :
    Same (translate v p) (translate v q) := by
  intro c
  obtain ⟨c', rfl⟩ := exists_add_left v c
  rw [mem_translate, mem_translate]
  exact h c'

theorem stepN_translate (r : Rule) (v : Cell) (n : Nat) (p : Pattern) :
    Same (stepN r n (translate v p)) (translate v (stepN r n p)) := by
  induction n generalizing p with
  | zero => exact Same.refl _
  | succ n ih =>
    show Same (stepN r n (stepR r (translate v p))) (translate v (stepN r n (stepR r p)))
    refine Same.trans (stepN_congr r (stepR_translate r v p) n) ?_
    refine Same.trans (ih (stepR r p)) ?_
    exact translate_congr v (Same.refl _)

/-! ## Boolean decision of `Same`. -/

theorem sameB_iff (p q : Pattern) : sameB p q = true ↔ Same p q := by
  simp only [sameB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h1, h2⟩ c; exact ⟨h1 c, h2 c⟩
  · intro h; exact ⟨fun c => (h c).mp, fun c => (h c).mpr⟩

end Life3D
