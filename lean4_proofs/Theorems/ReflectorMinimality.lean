import Life3D

/-!
# Unbounded reflector-half minimality over all of ℤ³

The LRAT certificates in lrat/ show that, inside the pad-2 box and with the reaction envelope and
approach corridor forced dead, no still-life completion of the 4 touched core cells of one symmetric
half of the 30-cell reflector has 7 or fewer cells.  This file proves a stronger statement with a short
kernel proof (no native_decide, no SAT certificate), dropping both the bounding box and the
forced-dead assumptions:

* bot_half_core_still_life_ge_8 / top_half_core_still_life_ge_8: EVERY still life of
  S3–6/B6,8,11,12 on ℤ³ that contains the 4 touched core cells of a half has at least 8 cells.
* both_halves_core_still_life_ge_16: every still life containing both halves' cores (8 cells) has at
  least 16 cells.

Argument (per half, e.g. bot core {(6,4,6), (6,4,7), (7,4,5), (7,4,8)}): the two outer core cells
(7,4,5) and (7,4,8) are live in a still life, so each needs at least 3 live Moore neighbours
(S = {3,…,6}).  Each has only one live neighbour inside the 4-cell core, so each needs at least 2
further live neighbours outside the core.  The Moore neighbourhoods of (7,4,5) and (7,4,8) are
disjoint (|8 − 5| = 3 > 2), so these are 4 + 2 + 2 = 8 distinct cells.  The two halves are 5 apart in
y, so their neighbourhoods are disjoint as well, giving at least 16 cells.
-/

namespace ReflectorMinimality
open Life3D

set_option maxRecDepth 100000

/-! ## Still lifes and survival. -/

/-- p is a still life of S3–6/B6,8,11,12. -/
def StillLife (p : Pattern) : Prop := Same (step p) p

/-- core is contained in p. -/
def Contains (p core : Pattern) : Prop := ∀ c ∈ core, c ∈ p

/-- A live cell of a still life survives, so its neighbour count is in S = {3,4,5,6}. -/
theorem still_live_survives {p : Pattern} (hs : StillLife p) {c : Cell} (hc : c ∈ p) :
    ruleOurs.S (nbrCount p c) = true := by
  have h : c ∈ stepR ruleOurs p := (hs c).mpr hc
  have h2 := (mem_stepR ruleOurs p c).mp h
  simpa [hc] using h2.2

theorem survives_count_ge_three {p : Pattern} {c : Cell} (h : ruleOurs.S (nbrCount p c) = true) :
    3 ≤ nbrCount p c := by
  have key : ∀ n : Nat, n < 3 → ruleOurs.S n = false := by decide
  by_cases h3 : 3 ≤ nbrCount p c
  · exact h3
  · rw [key _ (by omega)] at h
    cases h

/-! ## Counting helpers. -/

theorem length_filter_add_not {α : Type} (q : α → Bool) :
    ∀ l : List α, (l.filter q).length + (l.filter (fun a => !q a)).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_add_not q l
    cases h : q a <;> simp [h] <;> omega

theorem nodup_filter {α : Type} (q : α → Bool) : ∀ {l : List α}, l.Nodup → (l.filter q).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    cases q a
    · exact nodup_filter q h.2
    · refine List.nodup_cons.mpr ⟨?_, nodup_filter q h.2⟩
      intro hm
      exact h.1 (List.mem_filter.mp hm).1

theorem nodup_map_add (c : Cell) : ∀ {l : List Cell}, l.Nodup → (l.map (add c)).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_add c h.2⟩
    intro hm
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hm
    apply h.1
    have hb' : b = a := by
      obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b; obtain ⟨c1, c2, c3⟩ := c
      simp only [add, Prod.mk.injEq] at hab
      simp only [Prod.mk.injEq]
      omega
    rw [← hb']; exact hb

theorem offsets_nodup : offsets.Nodup := by decide

/-- The 26 neighbours of c. -/
def nbrs (c : Cell) : List Cell := offsets.map (add c)

theorem nbrs_nodup (c : Cell) : (nbrs c).Nodup := nodup_map_add c offsets_nodup

theorem mem_nbrs (c x : Cell) : x ∈ nbrs c ↔ ∃ d ∈ offsets, x = add c d := by
  simp [nbrs, eq_comm]

theorem nbrCount_eq_filter (p : Pattern) (c : Cell) :
    nbrCount p c = ((nbrs c).filter (fun x => p.contains x)).length := by
  rw [nbrCount_eq]
  simp [nbrs, List.filter_map, Function.comp_def]

/-! ## Distinct cells. -/

theorem length_le_of_nodup_subset : ∀ {l m : List Cell}, l.Nodup → (∀ x ∈ l, x ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hd, hsub => by
    rw [List.nodup_cons] at hd
    have ham : a ∈ m := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ l, x ∈ m.erase a := by
      intro x hx
      have hxm : x ∈ m := hsub x (List.mem_cons_of_mem _ hx)
      have hxa : x ≠ a := fun h => hd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr hxm
    have ih := length_le_of_nodup_subset hd.2 hsub'
    have hlen := List.length_erase_of_mem ham
    have hpos := List.length_pos_of_mem ham
    simp only [List.length_cons]
    omega

/-- p has at least n distinct live cells. -/
def HasAtLeast (p : Pattern) (n : Nat) : Prop :=
  ∃ w : List Cell, w.length = n ∧ w.Nodup ∧ ∀ x ∈ w, x ∈ p

theorem HasAtLeast.card_le {p : Pattern} {n : Nat} (h : HasAtLeast p n) : n ≤ p.eraseDups.length := by
  obtain ⟨w, hw, hd, hsub⟩ := h
  rw [← hw]
  exact length_le_of_nodup_subset hd (fun x hx => List.mem_eraseDups.mpr (hsub x hx))

/-! ## The core cells (from lrat/reflector_{bot,top}_pad2_le7.meta.json). -/

/-- Touched core cells of the bottom half. -/
def botCore : Pattern := [(6, 4, 6), (6, 4, 7), (7, 4, 5), (7, 4, 8)]
/-- Touched core cells of the top half. -/
def topCore : Pattern := [(6, 9, 6), (6, 9, 7), (7, 9, 5), (7, 9, 8)]

/-! ## Per-half bound. -/

/-- Live neighbours of an outer core cell o that lie outside core. -/
def extras (p core : Pattern) (o : Cell) : List Cell :=
  (nbrs o).filter (fun x => p.contains x && !core.contains x)

/-- Key counting step: if o is in core ⊆ p and p is a still life, and exactly one neighbour of o
lies in core, then o has at least two distinct live neighbours outside core. -/
theorem extras_length_ge_two {p core : Pattern} {o : Cell}
    (hs : StillLife p) (hcore : Contains p core) (ho : o ∈ core)
    (hone : ((nbrs o).filter (fun x => core.contains x)).length = 1) :
    2 ≤ (extras p core o).length ∧
    (∀ x ∈ extras p core o, x ∈ p ∧ x ∉ core ∧ x ∈ nbrs o) := by
  have hop : o ∈ p := hcore o ho
  have h3 : 3 ≤ nbrCount p o := survives_count_ge_three (still_live_survives hs hop)
  rw [nbrCount_eq_filter] at h3
  have hsplit := length_filter_add_not (fun x => core.contains x) ((nbrs o).filter (fun x => p.contains x))
  have hin : (((nbrs o).filter (fun x => p.contains x)).filter (fun x => core.contains x)) =
      (nbrs o).filter (fun x => core.contains x) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : x ∈ core
    · have hxp : x ∈ p := hcore x hx
      simp [hx, hxp]
    · simp [hx]
  have hout : (((nbrs o).filter (fun x => p.contains x)).filter (fun x => !core.contains x)) =
      extras p core o := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    exact Bool.and_comm _ _
  rw [hin, hout, hone] at hsplit
  refine ⟨by omega, ?_⟩
  intro x hx
  simp only [extras, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hx
  exact ⟨by simpa [List.contains_iff_mem] using hx.2.1,
         by simpa [List.contains_iff_mem] using hx.2.2, hx.1⟩

/-- Two cells whose z coordinates differ by at least 3 share no Moore neighbour. -/
theorem nbrs_disjoint_of_z {o o' x : Cell}
    (hy : 3 ≤ (o.2.2 - o'.2.2).natAbs)
    (hx : x ∈ nbrs o) (hx' : x ∈ nbrs o') : False := by
  obtain ⟨d, hd, hxd⟩ := (mem_nbrs o x).mp hx
  obtain ⟨d', hd', hxd'⟩ := (mem_nbrs o' x).mp hx'
  have h1 := (mem_offsets_iff d).mp hd
  have h2 := (mem_offsets_iff d').mp hd'
  rw [hxd'] at hxd
  simp only [add, Prod.mk.injEq] at hxd
  have hy1 := h1.2.2.1
  have hy2 := h2.2.2.1
  omega

/-- A witness list: core plus two extras of o₁ plus two extras of o₂. -/
theorem witness_of_extras {p core : Pattern} {o₁ o₂ a b c d : Cell}
    (hclen : core.length = 4) (hcd : core.Nodup) (hcore : Contains p core)
    (hab : a ≠ b) (hcd2 : c ≠ d)
    (ha : a ∈ p ∧ a ∉ core ∧ a ∈ nbrs o₁) (hb : b ∈ p ∧ b ∉ core ∧ b ∈ nbrs o₁)
    (hc : c ∈ p ∧ c ∉ core ∧ c ∈ nbrs o₂) (hd : d ∈ p ∧ d ∉ core ∧ d ∈ nbrs o₂)
    (hsep : ∀ x, x ∈ nbrs o₁ → ∀ y, y ∈ nbrs o₂ → x ≠ y) :
    (core ++ [a, b, c, d]).length = 8 ∧ (core ++ [a, b, c, d]).Nodup ∧
      (∀ x ∈ core ++ [a, b, c, d], x ∈ p) := by
  have hac := hsep a ha.2.2 c hc.2.2
  have had := hsep a ha.2.2 d hd.2.2
  have hbc := hsep b hb.2.2 c hc.2.2
  have hbd := hsep b hb.2.2 d hd.2.2
  refine ⟨by simp [hclen], ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hcd, ?_, ?_⟩
    · simp [hab, hcd2, hac, had, hbc, hbd]
    · intro x hx y hy hxy
      subst hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ha.2.1 hx
      · exact hb.2.1 hx
      · exact hc.2.1 hx
      · exact hd.2.1 hx
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hcore x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ha.1
      · exact hb.1
      · exact hc.1
      · exact hd.1

/-- Extract two distinct extras. -/
theorem two_extras {p core : Pattern} {o : Cell} (hs : StillLife p) (hcore : Contains p core)
    (ho : o ∈ core) (hone : ((nbrs o).filter (fun x => core.contains x)).length = 1) :
    ∃ a b, a ≠ b ∧ (a ∈ p ∧ a ∉ core ∧ a ∈ nbrs o) ∧ (b ∈ p ∧ b ∉ core ∧ b ∈ nbrs o) := by
  obtain ⟨hlen, hmem⟩ := extras_length_ge_two hs hcore ho hone
  have hnd : (extras p core o).Nodup := nodup_filter _ (nbrs_nodup o)
  match he : extras p core o with
  | a :: b :: _ =>
    rw [he] at hnd hmem
    refine ⟨a, b, ?_, hmem a (by simp), hmem b (by simp)⟩
    intro h
    rw [List.nodup_cons] at hnd
    exact hnd.1 (by simp [h])
  | [] => rw [he] at hlen; simp at hlen
  | [_] => rw [he] at hlen; simp at hlen

/-- Generic per-half bound. -/
theorem half_bound {p core : Pattern} {o₁ o₂ : Cell}
    (hclen : core.length = 4) (hcd : core.Nodup)
    (hs : StillLife p) (hcore : Contains p core) (ho₁ : o₁ ∈ core) (ho₂ : o₂ ∈ core)
    (h₁ : ((nbrs o₁).filter (fun x => core.contains x)).length = 1)
    (h₂ : ((nbrs o₂).filter (fun x => core.contains x)).length = 1)
    (hy : 3 ≤ (o₁.2.2 - o₂.2.2).natAbs) :
    ∃ w : List Cell, w.length = 8 ∧ w.Nodup ∧ (∀ x ∈ w, x ∈ p) ∧
      ∀ x ∈ w, x ∈ core ∨ x ∈ nbrs o₁ ∨ x ∈ nbrs o₂ := by
  obtain ⟨a, b, hab, ha, hb⟩ := two_extras hs hcore ho₁ h₁
  obtain ⟨c, d, hcd2, hc, hd⟩ := two_extras hs hcore ho₂ h₂
  have hsep : ∀ x, x ∈ nbrs o₁ → ∀ y, y ∈ nbrs o₂ → x ≠ y := by
    intro x hx y hy' hxy
    subst hxy
    exact nbrs_disjoint_of_z hy hx hy'
  obtain ⟨hl, hd', hm⟩ := witness_of_extras hclen hcd hcore hab hcd2 ha hb hc hd hsep
  refine ⟨core ++ [a, b, c, d], hl, hd', hm, ?_⟩
  intro x hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | rfl | rfl | rfl | rfl
  · exact Or.inl hx
  · exact Or.inr (Or.inl ha.2.2)
  · exact Or.inr (Or.inl hb.2.2)
  · exact Or.inr (Or.inr hc.2.2)
  · exact Or.inr (Or.inr hd.2.2)

/-- **Bottom half, unbounded**: every still life of S3–6/B6,8,11,12 on ℤ³ containing the 4 touched
core cells {(6,4,6), (6,4,7), (7,4,5), (7,4,8)} has at least 8 distinct live cells. -/
theorem bot_half_core_still_life_ge_8 (p : Pattern) (hs : StillLife p) (hc : Contains p botCore) :
    HasAtLeast p 8 := by
  obtain ⟨w, hl, hd, hm, _⟩ := half_bound (core := botCore) (o₁ := (7, 4, 5)) (o₂ := (7, 4, 8))
    (by decide) (by decide) hs hc (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨w, hl, hd, hm⟩

/-- **Top half, unbounded**: every still life of S3–6/B6,8,11,12 on ℤ³ containing the 4 touched
core cells {(6,9,6), (6,9,7), (7,9,5), (7,9,8)} has at least 8 distinct live cells. -/
theorem top_half_core_still_life_ge_8 (p : Pattern) (hs : StillLife p) (hc : Contains p topCore) :
    HasAtLeast p 8 := by
  obtain ⟨w, hl, hd, hm, _⟩ := half_bound (core := topCore) (o₁ := (7, 9, 5)) (o₂ := (7, 9, 8))
    (by decide) (by decide) hs hc (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨w, hl, hd, hm⟩

theorem bot_half_core_card_ge_8 (p : Pattern) (hs : StillLife p) (hc : Contains p botCore) :
    8 ≤ p.eraseDups.length := (bot_half_core_still_life_ge_8 p hs hc).card_le

theorem top_half_core_card_ge_8 (p : Pattern) (hs : StillLife p) (hc : Contains p topCore) :
    8 ≤ p.eraseDups.length := (top_half_core_still_life_ge_8 p hs hc).card_le

/-! ## Both halves together. -/

theorem y_of_bot_core {x : Cell} (h : x ∈ botCore) : 3 ≤ x.2.1 ∧ x.2.1 ≤ 5 := by
  revert h; revert x; decide

theorem y_of_top_core {x : Cell} (h : x ∈ topCore) : 8 ≤ x.2.1 ∧ x.2.1 ≤ 10 := by
  revert h; revert x; decide

theorem y_of_nbrs {o x : Cell} (lo hi : Int) (ho : lo ≤ o.2.1 ∧ o.2.1 ≤ hi) (h : x ∈ nbrs o) :
    lo - 1 ≤ x.2.1 ∧ x.2.1 ≤ hi + 1 := by
  obtain ⟨d, hd, hxd⟩ := (mem_nbrs o x).mp h
  have h1 := (mem_offsets_iff d).mp hd
  have hyx : x.2.1 = o.2.1 + d.2.1 := by
    have := congrArg (fun c : Cell => c.2.1) hxd
    simpa [add] using this
  have := h1.2.1
  omega

/-- **Both halves, unbounded**: every still life of S3–6/B6,8,11,12 on ℤ³ containing the 8 touched
core cells of both symmetric halves has at least 16 distinct live cells. -/
theorem both_halves_core_still_life_ge_16 (p : Pattern) (hs : StillLife p)
    (hb : Contains p botCore) (ht : Contains p topCore) : HasAtLeast p 16 := by
  obtain ⟨wb, hlb, hdb, hmb, hsb⟩ := half_bound (core := botCore) (o₁ := (7, 4, 5)) (o₂ := (7, 4, 8))
    (by decide) (by decide) hs hb (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨wt, hlt, hdt, hmt, hst⟩ := half_bound (core := topCore) (o₁ := (7, 9, 5)) (o₂ := (7, 9, 8))
    (by decide) (by decide) hs ht (by decide) (by decide) (by decide) (by decide) (by decide)
  have hyb : ∀ x ∈ wb, x.2.1 ≤ 5 := by
    intro x hx
    rcases hsb x hx with h | h | h
    · exact (y_of_bot_core h).2
    · exact (y_of_nbrs 4 4 (by decide) h).2
    · exact (y_of_nbrs 4 4 (by decide) h).2
  have hyt : ∀ x ∈ wt, 8 ≤ x.2.1 := by
    intro x hx
    rcases hst x hx with h | h | h
    · exact (y_of_top_core h).1
    · exact (y_of_nbrs 9 9 (by decide) h).1
    · exact (y_of_nbrs 9 9 (by decide) h).1
  refine ⟨wb ++ wt, by simp [hlb, hlt], ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hdb, hdt, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have h1 := hyb x hx
    have h2 := hyt x hy
    omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hmb x h
    · exact hmt x h

theorem both_halves_core_card_ge_16 (p : Pattern) (hs : StillLife p)
    (hb : Contains p botCore) (ht : Contains p topCore) : 16 ≤ p.eraseDups.length :=
  (both_halves_core_still_life_ge_16 p hs hb ht).card_le

end ReflectorMinimality
