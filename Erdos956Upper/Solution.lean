module

public import Solution.Configuration

/-!
# Erdős–Pach upper bound for disjoint translates

The displacement of any unit pair is on the boundary of (C − C) + B, where
B is the Euclidean unit disk. We separate centres into 26 classes and count
incidences with translates of the upper graph in each class. Pairs along
the two extreme vertical fibres contribute at most one further pair per
centre, after orienting them to the right.
-/

@[expose] public section

namespace Erdos956Upper

open Filter Asymptotics
open scoped Classical

variable {n : ℕ}

noncomputable def pairs (v : Fin n → Plane) (F : Fin n → Finset (Fin n)) :
    Finset (Finset Plane) :=
  (Finset.univ.sigma F).image fun p => {v p.1, v p.2}

lemma pairs_mem (v : Fin n → Plane) {F : Fin n → Finset (Fin n)} {i j : Fin n}
    (h : j ∈ F i) : ({v i, v j} : Finset Plane) ∈ pairs v F :=
  Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

lemma pairs_card (v : Fin n → Plane) (F : Fin n → Finset (Fin n)) :
    (pairs v F).card ≤ ∑ i, (F i).card := by
  rw [← Finset.card_sigma]
  exact Finset.card_image_le

noncomputable def extreme (A : Body) (p : Fin n → Pt) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => p j - p i ∈ A.K ∧ ∀ q ∈ A.K, q.1 ≤ (p j - p i).1

lemma extreme_card (A : Body) (v : Fin n → Plane) (p : Fin n → Pt)
    (hp : StrictMono fun i => (p i).1) :
    (pairs v (extreme A p)).card ≤ n := by
  apply (pairs_card _ _).trans
  have hle (i : Fin n) : (extreme A p i).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro j k hj hk
    obtain ⟨hj₁, hj₂⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨hk₁, hk₂⟩ := (Finset.mem_filter.mp hk).2
    exact hp.injective (sub_left_inj.mp (le_antisymm (hk₂ _ hj₁) (hj₂ _ hk₁)))
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i))

lemma union_bound (v : Fin n → Plane) (p : Fin n → Pt) (hp : StrictMono fun i => (p i).1)
    (G : Fin 26 → Family) :
    ((Finset.univ.biUnion (fun k => pairs v (upperSet (G k) p))).card : ℝ) ≤
      130 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
  let F k := pairs v (upperSet (G k) p)
  have hsum : ((Finset.univ.biUnion F).card : ℝ) ≤ ∑ k, ((F k).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := F))
  apply hsum.trans
  calc
    _ ≤ ∑ _k : Fin 26, 5 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
      apply Finset.sum_le_sum
      intro k _
      exact (Nat.cast_le.mpr (pairs_card v (upperSet (G k) p))).trans
        (sum_card_upperSet_le_five_mul_rpow (G k) p hp)
    _ = _ := by simp; ring

lemma configuration_bound {C : Set Plane} {X : Finset Plane} (h : IsConfiguration C X)
    (hn : 1 ≤ X.card) :
    ((unitPairs C X).card : ℝ) ≤ 131 * (X.card : ℝ) ^ ((4 : ℝ) / 3) := by
  obtain ⟨e, he⟩ := coordinates X
  obtain ⟨v, hv, hsurj, hp⟩ := sorted X e he
  obtain ⟨S, hcover, hsep⟩ := coloured h e
  let A := body h e
  let p (i : Fin X.card) := e (v i)
  let G k := A.graphs (S k) (hsep k)
  let W := Finset.univ.biUnion fun k => pairs v (upperSet (G k) p)
  let E := pairs v (extreme A p)
  have hgraph (i j) (hij : A.Upper (p j - p i)) : ({v i, v j} : Finset Plane) ∈ W := by
    obtain ⟨k, hk⟩ := hcover (v i) (hv i)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, pairs_mem v
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hij⟩)⟩
  have hright (i j) (hij : (p i).1 < (p j).1) (hK : p j - p i ∈ A.K)
      (hU : p j - p i ∉ A.U) : ({v i, v j} : Finset Plane) ∈ W ∪ E := by
    rcases A.orient hK hU (sub_pos.mpr hij) with hu | hu | hm
    · exact Finset.mem_union_left _ (hgraph i j hu)
    · rw [neg_sub] at hu
      rw [Finset.pair_comm]
      exact Finset.mem_union_left _ (hgraph j i hu)
    · exact Finset.mem_union_right _ (pairs_mem v (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hK, hm⟩))
  have hsub : unitPairs C X ⊆ W ∪ E := by
    intro z hz
    obtain ⟨hz, x, y, hne, rfl, hd⟩ := Finset.mem_filter.mp hz
    have hxy := (Finset.mem_powersetCard.mp hz).1
    obtain ⟨i, rfl⟩ := hsurj x (hxy (by simp))
    obtain ⟨j, rfl⟩ := hsurj y (hxy (by simp))
    obtain ⟨hK, hU⟩ := unit_shell h e hd
    rcases (ne_of_apply_ne v hne).lt_or_gt with hij | hji
    · exact hright i j (hp hij) hK hU
    · rw [Finset.pair_comm]
      refine hright j i (hp hji) (by rw [← neg_sub]; exact A.sym hK) ?_
      exact fun hm => hU (by simpa only [neg_sub] using A.symU hm)
  have hsum : ((unitPairs C X).card : ℝ) ≤ (W.card : ℝ) + (X.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      ((Finset.card_union_le W E).trans (Nat.add_le_add_left (extreme_card A v p hp) _))
  have hlin : (X.card : ℝ) ≤ (X.card : ℝ) ^ ((4 : ℝ) / 3) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (X.card : ℝ))
      (by exact_mod_cast hn) (show (1 : ℝ) ≤ 4 / 3 by norm_num)
  have hw : (W.card : ℝ) ≤ 130 * (X.card : ℝ) ^ ((4 : ℝ) / 3) := union_bound v p hp G
  linarith

/-- Erdős and Pach, *Variations on the theme of repeated distances* (1990). -/
theorem erdos_956.variants.erdos_pach_upper :
    (fun n : ℕ ↦ (h n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((4 : ℝ) / 3) := by
  refine IsBigO.of_bound 131 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hr : 0 ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hr]
  have hle : h n ≤ ⌊131 * (n : ℝ) ^ ((4 : ℝ) / 3)⌋₊ := by
    refine csSup_le' ?_
    rintro _ ⟨C, X, rfl, hc, rfl⟩
    exact Nat.le_floor (configuration_bound hc hn)
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))

end Erdos956Upper
