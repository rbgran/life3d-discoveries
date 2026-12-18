import Std.Data.HashMap
import Life3D

/-!
# A fast implementation of the transition function, proved equivalent to the specification.

`stepR` scans the pattern list once per neighbour query, which is fine for the specification but
slow for long simulations.  `fastStepR` builds a `Std.HashMap` from each cell to its live-neighbour
count in one pass, and `fastStepR_eq` proves it produces exactly the same set of cells as `stepR`.
-/

namespace Life3D
open Std

abbrev CM := HashMap Cell Nat

/-- Value stored at `e`, defaulting to 0. -/
def cnt (m : CM) (e : Cell) : Nat := (m[e]?).getD 0

/-- Add 1 to the count of every Moore neighbour of `c`. -/
def bump (c : Cell) (m : CM) : CM :=
  offsets.foldl (fun m d =>
    let e := add c d
    m.insert e (cnt m e + 1)) m

def countMap (p : Pattern) : CM :=
  let live := p.eraseDups
  let m0 : CM := live.foldl (fun m c => m.insert c 0) ∅
  live.foldl (fun m c => bump c m) m0

def fastStepR (r : Rule) (p : Pattern) : Pattern :=
  let m := countMap p
  (m.toList.filter fun (c, n) => if p.contains c then r.S n else r.B n).map Prod.fst

def fastStepN (r : Rule) : Nat → Pattern → Pattern
  | 0, p => p
  | n + 1, p => fastStepN r n (fastStepR r p)

def fastSteps (n : Nat) (p : Pattern) : Pattern := fastStepN ruleOurs n p

/-! ## Offset symmetry -/

set_option maxRecDepth 10000 in
theorem offsets_nodup : offsets.Nodup := by decide

theorem neg_mem_offsets' {d : Cell} (hd : d ∈ offsets) : (-d.1, -d.2.1, -d.2.2) ∈ offsets :=
  neg_mem_offsets hd

theorem add_neg' (e d : Cell) : add (add e (-d.1, -d.2.1, -d.2.2)) d = e := by
  obtain ⟨x, y, z⟩ := e; obtain ⟨x1, y1, z1⟩ := d
  simp only [add, Prod.mk.injEq]; omega

theorem add_neg'' (e d : Cell) : add (add e d) (-d.1, -d.2.1, -d.2.2) = e := by
  obtain ⟨x, y, z⟩ := e; obtain ⟨x1, y1, z1⟩ := d
  simp only [add, Prod.mk.injEq]; omega

theorem neg_neg' (d : Cell) : (-(-d.1), -(-d.2.1), -(-d.2.2)) = d := by
  obtain ⟨x, y, z⟩ := d; simp

theorem add_left_cancel'' (d : Cell) {a b : Cell} (h : add a d = add b d) : a = b := by
  obtain ⟨x, y, z⟩ := d; obtain ⟨x1, y1, z1⟩ := a; obtain ⟨x2, y2, z2⟩ := b
  simp only [add, Prod.mk.injEq] at h ⊢; omega

/-! ## `bump` -/

theorem cnt_insert (m : CM) (k e : Cell) (v : Nat) :
    cnt (m.insert k v) e = if k = e then v else cnt m e := by
  unfold cnt
  rw [HashMap.getElem?_insert]
  by_cases h : k = e
  · subst h; simp
  · have hb : (k == e) = false := beq_eq_false_iff_ne.mpr h
    simp [hb, h]

theorem mem_insert_iff (m : CM) (k e : Cell) (v : Nat) : e ∈ m.insert k v ↔ k = e ∨ e ∈ m := by
  rw [HashMap.mem_insert]
  constructor
  · rintro (h | h)
    · exact Or.inl (eq_of_beq h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (beq_iff_eq.mpr h)
    · exact Or.inr h

/-- Folding `bump` over a list of offsets `L` (from a nodup sublist of offsets). -/
theorem foldl_bump_cnt (c : Cell) (L : List Cell) (hL : ∀ d ∈ L, d ∈ offsets) (hN : L.Nodup)
    (m : CM) (e : Cell) :
    cnt (L.foldl (fun m d => let e := add c d; m.insert e (cnt m e + 1)) m) e =
      cnt m e + L.countP (fun d => add c d = e) := by
  induction L generalizing m with
  | nil => simp
  | cons d L ih =>
    simp only [List.foldl_cons]
    have hN' := List.nodup_cons.mp hN
    rw [ih (fun d' hd' => hL d' (List.mem_cons_of_mem _ hd')) hN'.2]
    rw [cnt_insert]
    by_cases h : add c d = e
    · rw [ite_eq_left h]
      have hz : L.countP (fun d' => add c d' = e) = 0 := by
        rw [List.countP_eq_zero]
        intro d' hd' he
        have he' : add c d' = e := of_decide_eq_true he
        have : d' = d := add_left_cancel'' c (by rw [add_comm' d' c, add_comm' d c, he', h])
        exact hN'.1 (this ▸ hd')
      have h1 : (d :: L).countP (fun d' => add c d' = e) = 1 := by
        simp [h, hz]
      rw [h1, hz, ← h]
    · rw [ite_eq_right h]
      have h1 : (d :: L).countP (fun d' => add c d' = e) = L.countP (fun d' => add c d' = e) := by
        simp [h]
      rw [h1]

theorem foldl_bump_mem (c : Cell) (L : List Cell) (m : CM) (e : Cell) :
    e ∈ L.foldl (fun m d => let e := add c d; m.insert e (cnt m e + 1)) m ↔
      e ∈ m ∨ ∃ d ∈ L, add c d = e := by
  induction L generalizing m with
  | nil => simp
  | cons d L ih =>
    simp only [List.foldl_cons]
    rw [ih]
    rw [mem_insert_iff]
    constructor
    · rintro (h | ⟨d', hd', he⟩)
      · rcases h with h | h
        · exact Or.inr ⟨d, List.mem_cons_self, h⟩
        · exact Or.inl h
      · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', he⟩
    · rintro (h | ⟨d', hd', he⟩)
      · exact Or.inl (Or.inr h)
      · rcases List.mem_cons.mp hd' with rfl | hd'
        · exact Or.inl (Or.inl he)
        · exact Or.inr ⟨d', hd', he⟩

theorem bump_cnt (c : Cell) (m : CM) (e : Cell) :
    cnt (bump c m) e = cnt m e + offsets.countP (fun d => add c d = e) :=
  foldl_bump_cnt c offsets (fun _ h => h) offsets_nodup m e

theorem bump_mem (c : Cell) (m : CM) (e : Cell) :
    e ∈ bump c m ↔ e ∈ m ∨ ∃ d ∈ offsets, add c d = e :=
  foldl_bump_mem c offsets m e

/-! ## Folding `bump` over the live cells -/

theorem countP_offsets_le_one (c e : Cell) : offsets.countP (fun d => add c d = e) ≤ 1 := by
  have hnd : (offsets.filter (fun d => add c d = e)).Nodup := offsets_nodup.filter _
  rw [List.countP_eq_length_filter]
  -- nodup list of cells all equal to one value has length ≤ 1
  match hf : offsets.filter (fun d => add c d = e) with
  | [] => simp
  | [_] => simp
  | a :: b :: rest =>
    exfalso
    rw [hf] at hnd
    have ha : a ∈ offsets.filter (fun d => add c d = e) := by rw [hf]; simp
    have hb : b ∈ offsets.filter (fun d => add c d = e) := by rw [hf]; simp
    have ha' := (List.mem_filter.mp ha).2
    have hb' := (List.mem_filter.mp hb).2
    have hab : a = b := add_left_cancel'' c (by
      rw [add_comm' a c, add_comm' b c, of_decide_eq_true ha', of_decide_eq_true hb'])
    have := List.nodup_cons.mp hnd
    exact this.1 (by simp [hab])

theorem foldl_bumps_cnt (L : List Cell) (m : CM) (e : Cell) :
    cnt (L.foldl (fun m c => bump c m) m) e =
      cnt m e + (L.map (fun c => offsets.countP (fun d => add c d = e))).sum := by
  induction L generalizing m with
  | nil => simp
  | cons c L ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, bump_cnt]
    omega

theorem foldl_bumps_mem (L : List Cell) (m : CM) (e : Cell) :
    e ∈ L.foldl (fun m c => bump c m) m ↔ e ∈ m ∨ ∃ c ∈ L, ∃ d ∈ offsets, add c d = e := by
  induction L generalizing m with
  | nil => simp
  | cons c L ih =>
    simp only [List.foldl_cons]
    rw [ih, bump_mem]
    constructor
    · rintro ((h | ⟨d, hd, he⟩) | ⟨c', hc', d, hd, he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨c, List.mem_cons_self, d, hd, he⟩
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', d, hd, he⟩
    · rintro (h | ⟨c', hc', d, hd, he⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hc' with rfl | hc'
        · exact Or.inl (Or.inr ⟨d, hd, he⟩)
        · exact Or.inr ⟨c', hc', d, hd, he⟩

theorem foldl_insert0_cnt (L : List Cell) (m : CM) (e : Cell) (hm : ∀ k, cnt m k = 0) :
    cnt (L.foldl (fun m c => m.insert c 0) m) e = 0 := by
  induction L generalizing m with
  | nil => exact hm e
  | cons c L ih =>
    simp only [List.foldl_cons]
    apply ih
    intro k
    rw [cnt_insert]
    split <;> simp [hm]

theorem foldl_insert0_mem (L : List Cell) (m : CM) (e : Cell) :
    e ∈ L.foldl (fun m c => m.insert c 0) m ↔ e ∈ m ∨ e ∈ L := by
  induction L generalizing m with
  | nil => simp
  | cons c L ih =>
    simp only [List.foldl_cons]
    rw [ih, mem_insert_iff]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inr h

theorem cnt_empty (e : Cell) : cnt (∅ : CM) e = 0 := by
  simp [cnt]

theorem not_mem_empty (e : Cell) : e ∉ (∅ : CM) := by
  intro h
  have := HashMap.mem_iff_contains.mp h
  simp at this

/-! ## Counting identity -/

theorem countP_offsets_pos_iff (c e : Cell) :
    offsets.countP (fun d => add c d = e) > 0 ↔ ∃ d ∈ offsets, add e d = c := by
  constructor
  · intro hpos
    have hex : ∃ d ∈ offsets, (fun d => decide (add c d = e)) d = true := by
      refine Classical.byContradiction fun hn => ?_
      have hz : offsets.countP (fun d => add c d = e) = 0 := by
        rw [List.countP_eq_zero]
        intro d hd hp
        exact hn ⟨d, hd, hp⟩
      omega
    obtain ⟨d, hd, he⟩ := hex
    have he : add c d = e := of_decide_eq_true he
    refine ⟨(-d.1, -d.2.1, -d.2.2), neg_mem_offsets hd, ?_⟩
    rw [← he, add_neg'']
  · intro hex
    obtain ⟨d, hd, he⟩ := hex
    have hmem : (-d.1, -d.2.1, -d.2.2) ∈ offsets := neg_mem_offsets hd
    have heq : add c (-d.1, -d.2.1, -d.2.2) = e := by rw [← he, add_neg'']
    refine Classical.byContradiction fun hn => ?_
    have hz : offsets.countP (fun d => add c d = e) = 0 := Nat.eq_zero_of_not_pos hn
    rw [List.countP_eq_zero] at hz
    exact hz _ hmem (decide_eq_true heq)

theorem sum_map_countP_eq (L : List Cell) (hN : L.Nodup) (e : Cell) :
    (L.map (fun c => offsets.countP (fun d => add c d = e))).sum =
      L.countP (fun c => decide (∃ d ∈ offsets, add e d = c)) := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have hN' := List.nodup_cons.mp hN
    rw [List.map_cons, List.sum_cons, ih hN'.2, List.countP_cons]
    have hle := countP_offsets_le_one c e
    by_cases h : ∃ d ∈ offsets, add e d = c
    · have hp : offsets.countP (fun d => add c d = e) = 1 := by
        have := (countP_offsets_pos_iff c e).mpr h
        omega
      simp [hp, h]
      omega
    · have hp : offsets.countP (fun d => add c d = e) = 0 := by
        refine Classical.byContradiction fun hn => ?_
        exact h ((countP_offsets_pos_iff c e).mp (Nat.pos_of_ne_zero hn))
      simp [hp, h]

theorem add_right_inj' (e : Cell) {a b : Cell} (h : add e a = add e b) : a = b :=
  add_left_cancel'' e (by rw [add_comm' a e, add_comm' b e]; exact h)

theorem nodup_eraseDups : ∀ (p : Pattern), p.eraseDups.Nodup := by
  intro p
  induction p using (measure List.length).wf.induction with
  | _ p ih =>
    match p with
    | [] => simp
    | a :: as =>
      rw [List.eraseDups_cons]
      refine List.nodup_cons.mpr ⟨?_, ih _ ?_⟩
      · simp
      · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem nodup_map_add (e : Cell) {A : List Cell} (h : A.Nodup) : (A.map (add e)).Nodup := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.map_cons]
    have h' := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, ih h'.2⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have : b = a := add_right_inj' e he
    exact h'.1 (this ▸ hb)

theorem nbrCount_eq_countP (p : Pattern) (e : Cell) :
    nbrCount p e = p.eraseDups.countP (fun c => decide (∃ d ∈ offsets, add e d = c)) := by
  rw [nbrCount, List.countP_eq_length_filter, List.countP_eq_length_filter]
  let A := offsets.filter (fun d => p.contains (add e d))
  let Bl := p.eraseDups.filter (fun c => decide (∃ d ∈ offsets, add e d = c))
  have hAnd : A.Nodup := offsets_nodup.filter _
  have hBnd : Bl.Nodup := (nodup_eraseDups p).filter _
  have hmap : (A.map (add e)).Nodup := nodup_map_add e hAnd
  have hsub1 : ∀ x ∈ A.map (add e), x ∈ Bl := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hdo, hp⟩ := List.mem_filter.mp hd
    apply List.mem_filter.mpr
    refine ⟨List.mem_eraseDups.mpr (by simpa using hp), ?_⟩
    exact decide_eq_true ⟨d, hdo, rfl⟩
  have hsub2 : ∀ x ∈ Bl, x ∈ A.map (add e) := by
    intro x hx
    obtain ⟨hxp, hxq⟩ := List.mem_filter.mp hx
    obtain ⟨d, hd, he⟩ := of_decide_eq_true hxq
    apply List.mem_map.mpr
    refine ⟨d, ?_, he⟩
    apply List.mem_filter.mpr
    refine ⟨hd, ?_⟩
    rw [he]
    simpa using List.mem_eraseDups.mp hxp
  have a1 : (A.map (add e)).length ≤ Bl.length :=
    List.Nodup.length_le_of_subset hmap hsub1
  have a2 : Bl.length ≤ (A.map (add e)).length :=
    List.Nodup.length_le_of_subset hBnd hsub2
  rw [List.length_map] at a1 a2
  show A.length = Bl.length
  omega

/-! ## Characterisation of `countMap` -/

theorem countMap_cnt (p : Pattern) (e : Cell) : cnt (countMap p) e = nbrCount p e := by
  unfold countMap
  simp only
  rw [foldl_bumps_cnt, foldl_insert0_cnt _ _ _ (fun k => cnt_empty k), Nat.zero_add]
  rw [sum_map_countP_eq _ (nodup_eraseDups p), nbrCount_eq_countP]

theorem mem_countMap (p : Pattern) (e : Cell) : e ∈ countMap p ↔ e ∈ candidates p := by
  unfold countMap
  simp only
  rw [foldl_bumps_mem, foldl_insert0_mem]
  simp only [not_mem_empty, false_or, List.mem_eraseDups]
  rw [mem_candidates]
  constructor
  · rintro (h | ⟨c, hc, d, hd, he⟩)
    · exact ⟨e, h, Or.inl rfl⟩
    · exact ⟨c, hc, Or.inr ⟨d, hd, he.symm⟩⟩
  · rintro ⟨a, ha, (h | ⟨d, hd, he⟩)⟩
    · exact Or.inl (h ▸ ha)
    · exact Or.inr ⟨a, ha, d, hd, he.symm⟩

/-! ## Equivalence of the fast step and the specification -/

theorem contains_eq_true_iff (p : Pattern) (c : Cell) : p.contains c = true ↔ c ∈ p := by
  simp

theorem mem_fastStepR (r : Rule) (p : Pattern) (c : Cell) :
    c ∈ fastStepR r p ↔ c ∈ countMap p ∧
      (if p.contains c then r.S (cnt (countMap p) c) = true else r.B (cnt (countMap p) c) = true) := by
  unfold fastStepR
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨c', n⟩, ⟨hmem, hcond⟩, rfl⟩
    have hn : (countMap p)[c']? = some n := HashMap.mem_toList_iff_getElem?_eq_some.mp hmem
    have hc : c' ∈ countMap p := HashMap.mem_iff_isSome_getElem?.mpr (by simp [hn])
    refine ⟨hc, ?_⟩
    have hcnt : cnt (countMap p) c' = n := by simp [cnt, hn]
    rw [hcnt]
    revert hcond
    cases p.contains c' <;> simp
  · rintro ⟨hc, hcond⟩
    obtain ⟨n, hn⟩ : ∃ n, (countMap p)[c]? = some n := by
      have := HashMap.mem_iff_isSome_getElem?.mp hc
      exact Option.isSome_iff_exists.mp this
    refine ⟨(c, n), ⟨HashMap.mem_toList_iff_getElem?_eq_some.mpr hn, ?_⟩, rfl⟩
    have hcnt : cnt (countMap p) c = n := by simp [cnt, hn]
    rw [hcnt] at hcond
    revert hcond
    cases p.contains c <;> simp

theorem fastStepR_same (r : Rule) (p : Pattern) : Same (fastStepR r p) (stepR r p) := by
  intro c
  rw [mem_fastStepR, mem_stepR, mem_countMap, countMap_cnt]
  simp only [List.contains_iff_mem]

theorem fastStepN_same (r : Rule) (n : Nat) (p : Pattern) :
    Same (fastStepN r n p) (stepN r n p) := by
  induction n generalizing p with
  | zero => exact Same.refl _
  | succ n ih =>
    simp only [fastStepN, stepN]
    exact (ih _).trans (stepN_congr r (fastStepR_same r p) n)

theorem fastSteps_same (n : Nat) (p : Pattern) : Same (fastSteps n p) (steps n p) :=
  fastStepN_same ruleOurs n p

/-- Transfer a Boolean `sameB` check done with the fast simulator to the specification. -/
theorem sameB_of_fast {n : Nat} {p q : Pattern} (h : sameB (fastSteps n p) q = true) :
    sameB (steps n p) q = true := by
  rw [sameB_iff] at h ⊢
  intro c
  rw [← fastSteps_same n p c]
  exact h c

theorem sameB_of_fastR {r : Rule} {n : Nat} {p q : Pattern}
    (h : sameB (fastStepN r n p) q = true) : sameB (stepN r n p) q = true := by
  rw [sameB_iff] at h ⊢
  intro c
  rw [← fastStepN_same r n p c]
  exact h c


theorem step_eq_steps_one (p : Pattern) : step p = steps 1 p := rfl
theorem stepR_eq_stepN_one (r : Rule) (p : Pattern) : stepR r p = stepN r 1 p := rfl

theorem all_contains_of_same {l q q' : Pattern} (h : Same q q') :
    l.all q.contains = l.all q'.contains := by
  have : q.contains = q'.contains := by
    funext c
    exact Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem]; exact h c)
  rw [this]

end Life3D



namespace Life3D
/-- Transfer for goals stated with the one-step `step`. -/
theorem sameB_step_of_fast {p q : Pattern} (h : sameB (fastSteps 1 p) q = true) :
    sameB (step p) q = true := sameB_of_fast h

/-- Transfer for goals stated with the one-step `stepR r`. -/
theorem sameB_stepR_of_fastR {r : Rule} {p q : Pattern}
    (h : sameB (fastStepN r 1 p) q = true) : sameB (stepR r p) q = true := sameB_of_fastR h

/-- Transfer for plain comparisons (no evolution). -/
theorem sameB_of_fast0 {p q : Pattern} (h : sameB (fastSteps 0 p) q = true) :
    sameB p q = true := sameB_of_fast h
end Life3D
