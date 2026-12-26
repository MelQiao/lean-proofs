module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Solution.Count

@[expose] public section

open SimpleGraph Finset Equiv

namespace CubicPathwidthLower

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Seven spare left vertices suffice to avoid the neighbours of either
endpoint in the switching argument below. -/
abbrev Pad (V : Type) := V ⊕ Fin 7

omit [Fintype V] in
private theorem spare (q : Triple (Pad V)) (x : Pad V) (i : Fin 3) :
    ∃ z : Pad V, (∀ a, z ≠ Sum.inl a) ∧
      (∀ k, q i z ≠ q k x) ∧ (∀ k, q i x ≠ q k z) := by
  let S := univ.image fun k ↦ (q i).symm (q k x)
  let T := univ.image fun k ↦ (q k).symm (q i x)
  let U := univ.image (Sum.inr : Fin 7 → Pad V)
  have hS : #S ≤ 3 := card_image_le.trans (by simp)
  have hT : #T ≤ 3 := card_image_le.trans (by simp)
  have hU : #U = 7 := by simp [U, card_image_of_injective _ Sum.inr_injective]
  have h : #(S ∪ T) < #U := (card_union_le _ _).trans_lt (by omega)
  obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card h
  obtain ⟨a, _, rfl⟩ := mem_image.mp hz
  refine ⟨Sum.inr a, by simp, fun k he ↦ hz' (mem_union_left _ ?_),
    fun k he ↦ hz' (mem_union_right _ ?_)⟩
  · exact mem_image.mpr ⟨k, mem_univ _, by rw [← he, symm_apply_apply]⟩
  · exact mem_image.mpr ⟨k, mem_univ _, by rw [he, symm_apply_apply]⟩

private def clashes (q : Triple V) : Finset (V × Fin 3 × Fin 3) :=
  univ.filter fun e ↦ e.2.1 ≠ e.2.2 ∧ q e.2.1 e.1 = q e.2.2 e.1

private def Supports (p : Triple V) (q : Triple (Pad V)) : Prop :=
  ∀ a i, ∃ j, q j (Sum.inl a) = Sum.inl (p i a)

/-- Switch a repeated edge with one at a spare vertex. Both new edges are
fresh. The other copy of the repeated edge preserves the original support. -/
private theorem complete (p : Triple V) :
    ∃ q : Triple (Pad V), Supports p q ∧ ∀ x, Function.Injective (fun i ↦ q i x) := by
  classical
  let D : Finset (Triple (Pad V)) := univ.filter (Supports p)
  have hd : D.Nonempty := by
    refine ⟨fun i ↦ Perm.sumCongr (p i) 1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact fun a i ↦ ⟨i, rfl⟩
  obtain ⟨q, hq, hmin⟩ := D.exists_min_image (fun q ↦ #(clashes q)) hd
  have hs := (mem_filter.mp hq).2
  refine ⟨q, hs, ?_⟩
  intro x i j he
  change q i x = q j x at he
  by_contra hij
  obtain ⟨z, hz, hzx, hxz⟩ := spare q x i
  let r : Triple (Pad V) := fun k ↦ if k = i then (swap x z).trans (q i) else q k
  have hsame (k : Fin 3) (hk : k ≠ i) : r k = q k := ite_eq_right hk
  have hrest (a : Pad V) (ha : a ≠ x) (ha' : a ≠ z) : r i a = q i a := by
    simp [r, swap_apply_of_ne_of_ne ha ha']
  have hr : r ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _, fun a k ↦ ?_⟩
    obtain ⟨l, hl⟩ := hs a k
    by_cases hli : l = i
    · subst l
      by_cases hax : Sum.inl a = x
      · exact ⟨j, by rw [hsame j (Ne.symm hij), hax, ← he, ← hax]; exact hl⟩
      · exact ⟨i, (hrest _ hax (hz a).symm).trans hl⟩
    · exact ⟨l, by rw [hsame l hli]; exact hl⟩
  have hfresh (k : Fin 3) (a : Pad V) (hk : k ≠ i) (ha : r i a = r k a) :
      q i a = q k a := by
    rw [hsame k hk] at ha
    by_cases hax : a = x
    · subst a
      exact False.elim (hzx k (by simpa [r] using ha))
    by_cases haz : a = z
    · subst a
      exact False.elim (hxz k (by simpa [r] using ha))
    rwa [hrest a hax haz] at ha
  have hsub : clashes r ⊆ clashes q := by
    rintro ⟨a, k, l⟩
    simp only [clashes, mem_filter, mem_univ, true_and]
    rintro ⟨hne, hkl⟩
    refine ⟨hne, ?_⟩
    by_cases hk : k = i
    · subst k
      exact hfresh _ _ hne.symm hkl
    by_cases hl : l = i
    · subst l
      exact (hfresh _ _ hne hkl.symm).symm
    rwa [hsame k hk, hsame l hl] at hkl
  apply (hmin r hr).not_gt
  refine card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨(x, i, j), ?_, ?_⟩)
  · exact mem_filter.mpr ⟨mem_univ _, hij, he⟩
  · simp [clashes, r, (Ne.symm hij), hzx j]

private def graph (q : Triple V) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl x, .inr y => ∃ i, q i x = y
    | .inr y, .inl x => ∃ i, q i x = y
    | _, _ => False
  symm := ⟨by rintro (x|x) (y|y) h <;> exact h⟩
  loopless := ⟨by rintro (x|x) h <;> exact h⟩

omit [Fintype V] [DecidableEq V] in
private theorem regular {n : ℕ} (e : (V ⊕ V) ≃ Fin n) (q : Triple V)
    (hq : ∀ x, Function.Injective (fun i ↦ q i x))
    [DecidableRel ((graph q).comap e.symm).Adj] :
    ((graph q).comap e.symm).IsRegularOfDegree 3 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  suffices ∃ f : Fin 3 → Fin n, Function.Injective f ∧
      ∀ w, ((graph q).comap e.symm).Adj v w ↔ ∃ i, f i = w by
    obtain ⟨f, hf, h⟩ := this
    have hs : ((graph q).comap e.symm).neighborFinset v = univ.image f := by
      ext w
      simp only [mem_neighborFinset, h, mem_image, mem_univ, true_and]
    rw [hs, card_image_of_injective _ hf]
    simp
  cases h : e.symm v with
  | inl x =>
    refine ⟨fun i ↦ e (.inr (q i x)), e.injective.comp
      (Sum.inr_injective.comp (hq x)), fun w ↦ ?_⟩
    rw [comap_adj, h]
    simp_rw [← e.eq_symm_apply]
    cases e.symm w <;> simp [graph]
  | inr y =>
    have hi : Function.Injective (fun i ↦ (q i).symm y) := by
      intro i j hij
      apply hq ((q i).symm y)
      change q i ((q i).symm y) = q j ((q i).symm y)
      rw [apply_symm_apply, show (q i).symm y = (q j).symm y from hij, apply_symm_apply]
    refine ⟨fun i ↦ e (.inl ((q i).symm y)), e.injective.comp
      (Sum.inl_injective.comp hi), fun w ↦ ?_⟩
    rw [comap_adj, h]
    simp_rw [← e.eq_symm_apply]
    cases e.symm w <;> simp [graph, Equiv.eq_symm_apply, eq_comm]

/-- Embed the support, with no condition on multiplicities, in a cubic simple graph. -/
theorem cubic_extension (p : Triple V) {n : ℕ} (hn : n = 2 * Fintype.card V + 14) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (L R : V → Fin n),
      G.IsRegularOfDegree 3 ∧ Function.Injective L ∧ Function.Injective R ∧
      (∀ x y, L x ≠ R y) ∧ ∀ i y, G.Adj (L ((p i).symm y)) (R y) := by
  classical
  obtain ⟨q, hs, hq⟩ := complete p
  let e : (Pad V ⊕ Pad V) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp [Pad]; omega)
  let G := (graph q).comap e.symm
  let : DecidableRel G.Adj := Classical.decRel _
  refine ⟨G, inferInstance, fun x ↦ e (.inl (.inl x)), fun y ↦ e (.inr (.inl y)),
    regular e q hq, e.injective.comp (Sum.inl_injective.comp Sum.inl_injective),
    e.injective.comp (Sum.inr_injective.comp Sum.inl_injective), by simp, ?_⟩
  intro i y
  rw [comap_adj, symm_apply_apply, symm_apply_apply]
  obtain ⟨j, hj⟩ := hs ((p i).symm y) i
  rw [apply_symm_apply] at hj
  exact ⟨j, hj⟩

end CubicPathwidthLower
