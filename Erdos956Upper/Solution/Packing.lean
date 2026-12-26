module

public import Solution.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic

/-!
# Separating the centres by a bounded colouring

For D = C − C, distinct centres avoid differences in D. We colour them so that
within any colour they avoid D − D. A slight thickening ensures the area argument
also works for points and segments.
-/

@[expose] public section

namespace Erdos956Upper

open Metric MeasureTheory
open scoped Pointwise ENNReal Classical

lemma compact_diff {C : Set Plane} (h : IsCompact C) : IsCompact (C - C) := by
  rw [sub_eq_add_neg]
  exact h.add h.neg

lemma neg_diff {C : Set Plane} {x : Plane} (h : x ∈ C - C) : -x ∈ C - C := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp h
  exact Set.mem_sub.mpr ⟨b, hb, a, ha, (neg_sub _ _).symm⟩

lemma avoiding_body {C : Set Plane} {X : Finset Plane} (h : IsConfiguration C X) :
    ∃ S : Set Plane, C - C ⊆ S ∧ IsCompact S ∧ Convex ℝ S ∧
      (∀ x ∈ S, -x ∈ S) ∧ 0 < (Measure.addHaar : Measure Plane) S ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x - y ∉ S := by
  let B := X.offDiag.image (fun p => p.1 - p.2)
  have havoid : C - C ⊆ (B : Set Plane)ᶜ := by
    intro z hz hzB
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hz
    obtain ⟨⟨x, y⟩, hp, he⟩ := Finset.mem_image.mp hzB
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hp
    change x - y = a - b at he
    exact Set.disjoint_left.mp (h.2.2.2 x hx y hy hne)
      ⟨b, hb, rfl⟩ ⟨a, ha, by dsimp; linear_combination (norm := module) -he⟩
  obtain ⟨r, hr, hsep⟩ := (compact_diff h.2.1).exists_cthickening_subset_open
    B.finite_toSet.isClosed.isOpen_compl havoid
  let S := C - C + closedBall (0 : Plane) r
  refine ⟨S, ?_, (compact_diff h.2.1).add (isCompact_closedBall _ _),
    (h.2.2.1.sub h.2.2.1).add (convex_closedBall _ _), ?_, ?_, ?_⟩
  · exact fun x hx => Set.mem_add.mpr ⟨x, hx, 0, mem_closedBall_self hr.le, add_zero x⟩
  · intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
    exact Set.mem_add.mpr ⟨-a, neg_diff ha, -b, by simpa [mem_closedBall] using hb,
      (neg_add _ _).symm⟩
  · apply lt_of_lt_of_le (measure_ball_pos Measure.addHaar (0 : Plane) hr) (measure_mono ?_)
    obtain ⟨a, ha⟩ := h.1
    exact fun x hx => Set.mem_add.mpr ⟨a - a, Set.mem_sub.mpr ⟨a, ha, a, ha, rfl⟩,
      x, ball_subset_closedBall hx, by simp⟩
  · intro x hx y hy hne hxy
    apply hsep (show x - y ∈ cthickening r (C - C) from ?_)
    · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
    obtain ⟨a, ha, b, hb, he⟩ := Set.mem_add.mp hxy
    rw [← he]
    apply closedBall_subset_cthickening ha
    simpa [mem_closedBall, dist_eq_norm] using hb

lemma packing {S : Set Plane} (hk : IsCompact S) (hv : Convex ℝ S)
    (hs : ∀ x ∈ S, -x ∈ S) (hp : 0 < (Measure.addHaar : Measure Plane) S)
    (x : Plane) (Y : Finset Plane)
    (hsep : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → y - z ∉ S)
    (hnear : ∀ y ∈ Y, y - x ∈ S - S) : Y.card ≤ 25 := by
  let μ : Measure Plane := Measure.addHaar
  let T (y : Plane) := (fun u => (2 : ℝ) • y + u) '' S
  have hd : (Y : Set Plane).PairwiseDisjoint T := by
    intro y hy z hz hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    apply hsep y hy z hz hne
    convert hv hb (hs a ha) (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num) using 1
    dsimp at he
    linear_combination (norm := module) -(1/2 : ℝ) • he
  have hsub : (⋃ y ∈ Y, T y) ⊆ (fun u => (2 : ℝ) • x + u) '' ((5 : ℝ) • S) := by
    refine Set.iUnion₂_subset fun y hy => ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, ha, b, hb, he⟩ := Set.mem_sub.mp (hnear y hy)
    have hm := hv ha (hs b hb) (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    have ht := hv hm hu (show (0 : ℝ) ≤ 4/5 by norm_num)
      (show (0 : ℝ) ≤ 1/5 by norm_num) (by norm_num)
    refine ⟨_, Set.mem_smul_set.mpr ⟨_, ht, rfl⟩, ?_⟩
    dsimp
    linear_combination (norm := module) (2 : ℝ) • he
  have hm : ∀ y, μ (T y) = μ S := fun y => by unfold T; rw [Set.image_add_left, measure_preimage_add]
  have h := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hd (fun y _ => (hk.image (continuous_const.add continuous_id)).measurableSet),
    Set.image_add_left, measure_preimage_add, μ.addHaar_smul_of_nonneg (by norm_num)] at h
  simp only [hm, Finset.sum_const, nsmul_eq_mul] at h
  have hle := (ENNReal.mul_le_mul_iff_left hp.ne' hk.measure_lt_top.ne).mp h
  norm_num [Plane] at hle
  exact_mod_cast hle

lemma separate_centres {C : Set Plane} {X : Finset Plane} (h : IsConfiguration C X) :
    ∃ f : Plane → Fin 26, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → f x = f y →
      x - y ∉ (C - C) - (C - C) := by
  obtain ⟨S, hsub, hk, hv, hs, hp, hsep⟩ := avoiding_body h
  suffices ∀ Y ⊆ X, ∃ f : Plane → Fin 26, ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → f x = f y →
      x - y ∉ S - S by
    obtain ⟨f, hf⟩ := this X Finset.Subset.rfl
    refine ⟨f, fun x hx y hy hne he hxy => hf x hx y hy hne he ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp hxy
    exact Set.mem_sub.mpr ⟨a, hsub ha, b, hsub hb, hab⟩
  intro Y
  induction Y using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 0, by simp⟩
  | @insert x Y hx ih =>
    intro hY
    have hYX := (Finset.insert_subset_iff.mp hY).2
    obtain ⟨f, hf⟩ := ih hYX
    let Z := Y.filter fun y => y - x ∈ S - S
    have hz : Z ⊆ X := (Finset.filter_subset _ _).trans hYX
    have hcard := packing hk hv hs hp x Z
      (fun y hy z hzz => hsep y (hz hy) z (hz hzz)) (fun _ hy => (Finset.mem_filter.mp hy).2)
    have hlt : (Z.image f).card < (Finset.univ : Finset (Fin 26)).card :=
      Finset.card_image_le.trans_lt (by simpa using Nat.lt_succ_of_le hcard)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hn : ∀ y ∈ Y, f y = i → y - x ∉ S - S :=
      fun y hy he hmem => hi (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hmem⟩, he⟩)
    let g := Function.update f x i
    have hg : ∀ y ∈ Y, g y = f y := fun _ hy =>
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    have hgx : g x = i := Function.update_self ..
    refine ⟨g, ?_⟩
    intro y hy z hz hne he hmem
    rcases Finset.mem_insert.mp hy with hyx | hyY <;>
      rcases Finset.mem_insert.mp hz with hzx | hzY
    · exact hne (hyx.trans hzx.symm)
    · subst y
      rw [hgx, hg _ hzY] at he
      exact hn z hzY he.symm (by simpa using neg_diff hmem)
    · subst z
      rw [hgx, hg _ hyY] at he
      exact hn y hyY he hmem
    · rw [hg _ hyY, hg _ hzY] at he
      exact hf y hyY z hzY hne he hmem

end Erdos956Upper
