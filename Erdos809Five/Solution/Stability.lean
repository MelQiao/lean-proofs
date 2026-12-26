module

public import Solution.Rows

/-!
Use the neighbourhood of a maximum-degree vertex as a first cut. Its sparseness forces
a maximum cut to miss very few edges. A large internal degree would then supply 200 rows
on a common set of neighbours, contradicting the colour budget. This makes the internal
edges at vertices with many missing neighbours cheaper than the missing edges themselves.
-/

@[expose] public section

namespace Erdos809Five

open SimpleGraph Finset

variable {n r : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {A B : Finset (Fin n)}

private lemma move (hm : ∀ S, arcs G S Sᶜ ≤ arcs G A Aᶜ) (x : Fin n) (hx : x ∈ A) :
    deg G x A ≤ deg G x Aᶜ := by
  have h := hm (A.erase x)
  rw [compl_erase, arcs_comm G (A.erase x)] at h
  have he : deg G x (A.erase x) = deg G x A := by
    simp [deg, filter_erase, erase_eq_of_notMem]
  have hi : arcs G (insert x Aᶜ) (A.erase x) = deg G x A + arcs G (A.erase x) Aᶜ := by
    rw [arcs_comm G (A.erase x), arcs, sum_insert (by simpa using hx), he]
    rfl
  rw [hi] at h
  have ht : arcs G (A.erase x) Aᶜ + deg G x Aᶜ = arcs G A Aᶜ := sum_erase_add A _ hx
  omega

private lemma cut_dense (hn : 0 < n) (he : G.edgeSet.ncard = n ^ 2 / 4 + 1)
    (hs : ∀ v, 1000000000000 * arcs G (G.neighborFinset v) (G.neighborFinset v) ≤ n ^ 2)
    (hm : ∀ S, arcs G S Sᶜ ≤ arcs G A B) :
    1000000000000 * (n ^ 2 / 4) ≤ 1000000000000 * arcs G A B + n ^ 2 := by
  obtain ⟨v, _, hv⟩ := exists_max_image univ (fun x ↦ deg G x univ)
    ⟨⟨0, hn⟩, mem_univ _⟩
  let U := G.neighborFinset v
  have hd : Disjoint U Uᶜ := disjoint_compl_right
  have hΔ : arcs G Uᶜ univ ≤ #Uᶜ * #U := by
    refine sum_le_card_nsmul _ _ _ fun x _ ↦ (hv x (mem_univ _)).trans ?_
    simp [U, neighborFinset_eq_filter, deg]
  have h' := arcs_union G hd Uᶜ
  rw [union_compl, arcs_comm G univ] at h'
  have h := arcs_split G hd
  rw [union_compl, arcs_univ, he] at h
  have hprod := prod_le (part_card hd.symm (by rw [union_comm, union_compl]))
  have hu : 1000000000000 * arcs G U U ≤ n ^ 2 := hs v
  have := hm U
  omega

private lemma balanced (hc : #A + #B = n) (hn : 10000 ≤ n)
    (h : 1000000000000 * (n ^ 2 / 4) ≤ 1000000000000 * (#A * #B) + n ^ 2) :
    45 * n ≤ 100 * #B := by
  by_contra! hb
  have h' : 100 * #B ≤ 45 * n := hb.le
  have h'' : 55 * n ≤ 100 * #A := by omega
  have hsum := congrArg (fun t : ℕ ↦ n * t) hc
  have he : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 3 := by omega
  nlinarith [Nat.mul_le_mul_left n hn]

private lemma few_bad (hn : 0 < n)
    (h : 1000000000000 * (∑ x ∈ A, #(holes G B x)) ≤ n ^ 2) :
    #(A.filter fun x ↦ n / 1000000 < #(holes G B x)) ≤ n / 10000 := by
  let D := A.filter fun x ↦ n / 1000000 < #(holes G B x)
  have hl : #D * n ≤ 1000000 * (∑ x ∈ A, #(holes G B x)) := by
    calc
      _ = ∑ _x ∈ D, n := by simp
      _ ≤ ∑ x ∈ D, 1000000 * #(holes G B x) := by
        exact sum_le_sum fun x hx ↦ by have := (mem_filter.mp hx).2; omega
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
  apply Nat.le_div_iff_mul_le (by decide : 0 < 10000) |>.mpr
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [mul_right_comm]
  change #D * n * 10000 ≤ _
  rw [sq] at h
  omega

private lemma internal_degree (P : Paint G r) (hr : r ≤ n / 2 + 2) (hn : 1000000 ≤ n)
    (h : 1000000000000 * (∑ x ∈ A, #(holes G B x)) ≤ n ^ 2)
    (u : Fin n) (hu : deg G u A ≤ deg G u B) : deg G u A ≤ n / 300 := by
  by_contra! hdeg
  let D := A.filter fun x ↦ n / 1000000 < #(holes G B x)
  have hD : #D ≤ n / 10000 := few_bad (by omega) h
  have ht := card_le_card_sdiff_add_card (s := A.filter (G.Adj u)) (t := D)
  change deg G u A ≤ _ at ht
  obtain ⟨T, ht', hT⟩ := exists_subset_card_eq
    (show 200 ≤ #(A.filter (G.Adj u) \ D) by omega)
  have huT : ∀ x ∈ T, G.Adj u x := fun x hx ↦ (mem_filter.mp
    (mem_sdiff.mp (ht' hx)).1).2
  obtain ⟨X, hXB, hX, hTX⟩ := common G (T := T) (k := n / 1000000)
    (filter_subset (G.Adj u) B) (by
      intro a ha
      obtain ⟨h₁, h₂⟩ := mem_sdiff.mp (ht' ha)
      exact le_of_not_gt fun h₃ ↦ h₂ (mem_filter.mpr ⟨(mem_filter.mp h₁).1, h₃⟩))
  rw [hT] at hX
  change deg G u B ≤ _ at hX
  have he := rectangle P (show 2 ≤ #T by omega) (show 2 ≤ #X by omega) hTX
    (fun a ha d hd _ ↦ ⟨u, (huT a ha).symm, (huT d hd).ne,
      fun _ hx ↦ (mem_filter.mp (hXB hx)).2⟩)
  rw [hT] at he
  omega

private lemma charge (P : Paint G r) (hr : r ≤ n / 2 + 2) (hn : 1000000 ≤ n)
    (hs : 45 * n ≤ 100 * #B) (hm : ∀ x ∈ A, deg G x A ≤ deg G x B)
    (h : 1000000000000 * (n ^ 2 / 4) ≤ 1000000000000 * arcs G A B + n ^ 2)
    (hp : #A * #B ≤ n ^ 2 / 4) :
    3 * arcs G A A ≤ 6 + (#A * #B - arcs G A B) := by
  have he := defect G A B
  have ht : 1000000000000 * (∑ x ∈ A, #(holes G B x)) ≤ n ^ 2 := by omega
  let D := A.filter fun x ↦ n / 50 < #(holes G B x)
  have hg : arcs G (A \ D) (A \ D) ≤ 2 := by
    apply good_edges P hr (by omega) hs
    intro a ha
    obtain ⟨ha, hd⟩ := mem_sdiff.mp ha
    exact le_of_not_gt fun h ↦ hd (mem_filter.mpr ⟨ha, h⟩)
  have hd : 6 * arcs G (A ∩ D) A ≤ ∑ x ∈ A, #(holes G B x) := by
    rw [arcs, mul_sum]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset inter_subset_left)
    intro x hx
    obtain ⟨ha, hx⟩ := mem_inter.mp hx
    have := internal_degree P hr hn ht x (hm x ha)
    have := (mem_filter.mp hx).2
    omega
  have := arcs_trim G A D
  omega

/-- A putative counterexample has at most one edge on each side of a maximum cut. -/
theorem stability (P : Paint G r) (hr : r ≤ n / 2 + 2) (hn : 1000000 ≤ n)
    (he : G.edgeSet.ncard = n ^ 2 / 4 + 1)
    (hs : ∀ v, 1000000000000 * arcs G (G.neighborFinset v) (G.neighborFinset v) ≤ n ^ 2) :
    ∃ A B, Disjoint A B ∧ A ∪ B = univ ∧ arcs G A A ≤ 2 ∧ arcs G B B ≤ 2 := by
  obtain ⟨A, _, hA⟩ := exists_max_image univ (fun S ↦ arcs G S Sᶜ)
    ⟨∅, mem_univ _⟩
  let B := Aᶜ
  have hd : Disjoint A B := disjoint_compl_right
  have hu : A ∪ B = univ := union_compl A
  have hc := part_card hd hu
  have hp := prod_le hc
  have hm : ∀ S, arcs G S Sᶜ ≤ arcs G A B := fun S ↦ hA S (mem_univ _)
  have h := cut_dense (by omega) he hs hm
  have h' := h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (arcs_le G A B)) _)
  have hb := balanced hc (by omega) h'
  have ha := balanced (A := B) (B := A) (by omega) (by omega) (by rw [mul_comm #B]; exact h')
  have h₁ := charge P hr hn hb (move hm) h hp
  have hm' : ∀ S, arcs G S Sᶜ ≤ arcs G B Bᶜ := by
    intro S
    rw [show Bᶜ = A from compl_compl _, arcs_comm G B A]
    exact hm S
  have h₂ := charge P hr hn ha (A := B)
    (by simpa only [show Bᶜ = A from compl_compl _] using move hm')
    (by rw [arcs_comm]; exact h) (by rw [mul_comm]; exact hp)
  rw [mul_comm #B, arcs_comm G B A] at h₂
  have ht := arcs_split G hd
  rw [hu, arcs_univ, he] at ht
  have hq := arcs_le G A B
  exact ⟨A, B, hd, hu, by omega, by omega⟩

end Erdos809Five
