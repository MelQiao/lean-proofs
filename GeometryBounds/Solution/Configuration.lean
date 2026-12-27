module

public import Solution.Packing
public import Solution.Graphs

/-!
# From the distance of two translates to a boundary displacement

The coordinate change is a shear applied to both centres and bodies. All
Euclidean norm calculations are performed before the change of coordinates.
-/

@[expose] public section

namespace Erdos956Upper

open Metric
open scoped Pointwise Classical

noncomputable def shear (t : ℝ) : Pt ≃ₗ[ℝ] Pt where
  toFun p := (p.1 + t * p.2, p.2)
  invFun p := (p.1 - t * p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp; ring
  map_smul' a p := by ext <;> simp; ring

lemma coordinates (X : Finset Plane) :
    ∃ e : Plane ≃L[ℝ] Pt, Set.InjOn (fun p => (e p).1) (X : Set Plane) := by
  let bad := (X ×ˢ X).image fun p => (p.2 0 - p.1 0) / (p.1 1 - p.2 1)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).trans
    ((LinearEquiv.finTwoArrow ℝ ℝ).trans (shear t)).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  intro x hx y hy he
  change x 0 + t * x 1 = y 0 + t * y 1 at he
  by_cases h : x 1 = y 1
  · ext i
    fin_cases i
    · rw [h] at he
      exact add_right_cancel he
    · exact h
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)

lemma sorted (X : Finset Plane) (e : Plane ≃L[ℝ] Pt)
    (hinj : Set.InjOn (fun p => (e p).1) (X : Set Plane)) :
    ∃ v : Fin X.card → Plane, (∀ i, v i ∈ X) ∧ (∀ x ∈ X, ∃ i, v i = x) ∧
      StrictMono (fun i => (e (v i)).1) := by
  let T := X.image fun p => (e p).1
  have hT : T.card = X.card := Finset.card_image_of_injOn hinj
  let f := T.orderEmbOfFin hT
  have hex (i : Fin X.card) : ∃ x ∈ X, (e x).1 = f i :=
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem T hT i)
  choose v hv hvx using hex
  refine ⟨v, hv, ?_, ?_⟩
  · intro x hx
    have hmem : (e x).1 ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin T hT]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, hinj (hv i) hx ((hvx i).trans hi)⟩
  · intro i j hij
    dsimp
    rw [hvx, hvx]
    exact f.strictMono hij

variable {C : Set Plane} {X : Finset Plane}

noncomputable def body (h : IsConfiguration C X) (e : Plane ≃L[ℝ] Pt) : Body where
  D := e '' (C - C)
  B := e '' closedBall 0 1
  compactD := (compact_diff h.2.1).image e.continuous
  compactB := (isCompact_closedBall _ _).image e.continuous
  convexD := (h.2.2.1.sub h.2.2.1).linear_image e.toLinearEquiv.toLinearMap
  strictB := (strictConvex_closedBall ℝ _ _).linear_image e.toLinearEquiv.toLinearMap e.isOpenMap
  zeroD := by
    obtain ⟨a, ha⟩ := h.1
    exact ⟨a - a, Set.mem_sub.mpr ⟨a, ha, a, ha, rfl⟩, by simp⟩
  zeroB := e.isOpenMap.image_interior_subset _ ⟨0, by simp [interior_closedBall'], map_zero e⟩
  symD := by
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨-d, neg_diff hd, map_neg e d⟩
  symB := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨-b, by simpa [mem_closedBall] using hb, map_neg e b⟩

lemma translateDistance_le (h : C.Nonempty) (x y c : Plane) (hc : c ∈ C)
    (d : Plane) (hd : d ∈ C) : translateDistance C x y ≤ dist (c + x) (d + y) := by
  have : Nonempty C := h.to_subtype
  unfold translateDistance
  apply ciInf_le_of_le _ (⟨c, hc⟩ : C)
  · apply ciInf_le _ (⟨d, hd⟩ : C)
    exact ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨_, rfl⟩
    exact le_ciInf fun _ => dist_nonneg

set_option maxHeartbeats 600000 in
lemma exists_closest (h : IsConfiguration C X) (x y : Plane) :
    ∃ a ∈ C, ∃ b ∈ C, dist (a + x) (b + y) = translateDistance C x y ∧
      ∀ c ∈ C, ∀ d ∈ C, translateDistance C x y ≤ dist (c + x) (d + y) := by
  let F (p : Plane × Plane) := dist (p.1 + x) (p.2 + y)
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmin⟩ := (h.2.1.prod h.2.1).exists_isMinOn (h.1.prod h.1)
    (show ContinuousOn F _ by unfold F; fun_prop)
  have hle := translateDistance_le h.1 x y
  refine ⟨a, ha, b, hb, le_antisymm ?_ (hle a ha b hb), hle⟩
  have : Nonempty C := h.1.to_subtype
  unfold translateDistance
  refine le_ciInf fun c => le_ciInf fun d => ?_
  change F (a, b) ≤ F (c.val, d.val)
  exact hmin (show (c.val, d.val) ∈ C ×ˢ C from ⟨c.property, d.property⟩)

lemma unit_shell (h : IsConfiguration C X) (e : Plane ≃L[ℝ] Pt) {x y : Plane}
    (hd : translateDistance C x y = 1) :
    e y - e x ∈ (body h e).K ∧ e y - e x ∉ (body h e).U := by
  obtain ⟨a, ha, b, hb, he, hle⟩ := exists_closest h x y
  constructor
  · refine Set.mem_add.mpr ⟨e (a - b), ⟨_, Set.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩, rfl⟩,
      e ((b + y) - (a + x)), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm, he, hd]
    · simp only [map_add, map_sub]; abel
  · intro hu
    obtain ⟨_, ⟨_, hd', rfl⟩, u, hu, heu⟩ := Set.mem_add.mp hu
    obtain ⟨c, hc, d, hdC, rfl⟩ := Set.mem_sub.mp hd'
    have hpre : e.symm u ∈ interior (closedBall (0 : Plane) 1) := by
      have hh := e.symm.isOpenMap.image_interior_subset _ ⟨u, hu, rfl⟩
      exact interior_mono (show e.symm '' (body h e).B ⊆ closedBall (0 : Plane) 1 by
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa using hv) hh
    rw [interior_closedBall', mem_ball, dist_zero_right] at hpre
    have heq : e.symm u = (d + y) - (c + x) := by
      apply e.injective
      rw [e.apply_symm_apply]
      simp only [map_add, map_sub] at heu ⊢
      linear_combination (norm := module) heu
    rw [heq, ← dist_eq_norm, dist_comm, ← hd] at hpre
    exact hpre.not_ge (hle c hc d hdC)

lemma coloured (h : IsConfiguration C X) (e : Plane ≃L[ℝ] Pt) :
    ∃ S : Fin 26 → Set Pt, (∀ x ∈ X, ∃ i, e x ∈ S i) ∧
      ∀ i, ∀ c ∈ S i, ∀ d ∈ S i, c ≠ d → d - c ∉ (body h e).D - (body h e).D := by
  obtain ⟨f, hf⟩ := separate_centres h
  refine ⟨fun i => e '' {x | x ∈ X ∧ f x = i}, fun x hx => ⟨f x, x, ⟨hx, rfl⟩, rfl⟩, ?_⟩
  rintro i _ ⟨x, ⟨hx, hxi⟩, rfl⟩ _ ⟨y, ⟨hy, hyi⟩, rfl⟩ hne hsub
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, he⟩ := Set.mem_sub.mp hsub
  exact hf y hy x hx (ne_of_apply_ne e hne.symm) (hyi.trans hxi.symm)
    (Set.mem_sub.mpr ⟨a, ha, b, hb, e.injective (by simpa only [map_sub] using he)⟩)

end Erdos956Upper
