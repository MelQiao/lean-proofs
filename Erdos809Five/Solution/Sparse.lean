module

public import Solution.Common
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-!
Inside a neighbourhood any simple three-edge path extends to a five-cycle. Discard low-degree
vertices and encode each ordered remaining edge as a triangle on its endpoints and its colour.
The resulting triangles are edge-disjoint and there are no others. Triangle removal then bounds
the number of edges. This is the induced-matching argument behind the linear-colour obstruction
for three-edge paths (compare Burr, Erdős, Graham and Sós, §6).
-/

@[expose] public section

namespace Erdos809Five

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles Filter

variable {n r : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

private lemma wedge (P : Paint G r) {v a b c : Fin n}
    (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c)
    (ab : G.Adj a b) (bc : G.Adj b c)
    (hd : 3 ≤ deg G c (G.neighborFinset v)) (he : P.col a b = P.col b c) : a = c := by
  by_contra h
  obtain ⟨d, hd, hne⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_le_two (a := a) (b := b)) (show 2 < _ from hd))
  simp only [mem_filter, mem_neighborFinset] at hd
  simp only [mem_insert, mem_singleton, not_or] at hne
  exact (P.rainbow ab bc hd.2 hd.1.symm va h (Ne.symm hne.2) vc.ne.symm hne.1 vb.ne).1 he

private lemma encode (P : Paint G r) (v : Fin n) (A : Finset (Fin n))
    (hA : ∀ x ∈ A, G.Adj v x ∧ 3 ≤ deg G x (G.neighborFinset v)) :
    ∃ T : Finset (Fin n × Fin n × Fin r), #T = arcs G A A ∧
      ExplicitDisjoint T ∧ NoAccidental T := by
  let E := (A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2
  let f (p : Fin n × Fin n) := (p.1, p.2, P.col p.1 p.2)
  let T := E.image f
  have mem {a b i} : (a, b, i) ∈ T → a ∈ A ∧ b ∈ A ∧ G.Adj a b ∧ P.col a b = i := by
    simp [T, E, f, and_assoc]
  refine ⟨T, ?_, ⟨?_, ?_, ?_⟩, ⟨?_⟩⟩
  · rw [arcs_eq]
    exact card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp [f] at h; simp [h])
  · intro a b i c hab hcb
    obtain ⟨ha, hb, ab, hi⟩ := mem hab
    obtain ⟨hc, _, cb, hi'⟩ := mem hcb
    exact wedge P (hA a ha).1 (hA b hb).1 (hA c hc).1 ab cb.symm (hA c hc).2
      (by rw [hi, P.symm b c, hi'])
  · intro a b i c hab hac
    obtain ⟨ha, hb, ab, hi⟩ := mem hab
    obtain ⟨_, hc, ac, hi'⟩ := mem hac
    exact wedge P (hA b hb).1 (hA a ha).1 (hA c hc).1 ab.symm ac (hA c hc).2
      (by rw [P.symm b a, hi, hi'])
  · intro a b i j h h'
    exact (mem h).2.2.2.symm.trans (mem h').2.2.2
  · intro a x b y i j hxb hay hab
    obtain ⟨hx, hb, xb, hi⟩ := mem hxb
    obtain ⟨ha, hy, ay, hi'⟩ := mem hay
    have ab := (mem hab).2.2.1
    by_cases h : x = y
    · subst y
      have hba := wedge P (hA b hb).1 (hA x hx).1 (hA a ha).1 xb.symm ay.symm
        (hA a ha).2 (by rw [P.symm b x, hi, P.symm x a, hi'])
      exact (ab.ne hba.symm).elim
    by_cases hax : a = x
    · exact .inl hax
    by_cases hby : b = y
    · exact .inr (.inl hby)
    exact ((P.rainbow xb ab.symm ay (hA y hy).1.symm (hA x hx).1 (Ne.symm hax) hby
      (hA a ha).1.ne.symm (Ne.symm h) (hA b hb).1.ne).2 (hi.trans hi'.symm)).elim

/-- The bound holds uniformly over all colourings with at most n colours. -/
theorem sparse : ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ), r ≤ n → Paint G r → ∀ v, 1000000000000 * arcs G (G.neighborFinset v)
      (G.neighborFinset v) ≤ n ^ 2 := by
  let ε : ℝ := 1 / 100000000000000
  have hp : 0 < triangleRemovalBound ε := triangleRemovalBound_pos (by unfold ε; norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / triangleRemovalBound ε)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 10000000000000] with n hn hn'
  intro G inst r hr P v
  let A := G.neighborFinset v
  let X := A.filter fun x ↦ deg G x A < 3
  obtain ⟨T, hT, hD, hA⟩ := encode P v (A \ X) (by
    intro x hx
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
    exact ⟨(G.mem_neighborFinset _ _).mp hx, le_of_not_gt fun h ↦ hx' (mem_filter.mpr ⟨hx, h⟩)⟩)
  have small : 2000000000000 * #T ≤ n ^ 2 := by
    by_contra! h
    have ht : ε * ((Fintype.card (Fin n) + Fintype.card (Fin n) +
        Fintype.card (Fin r)) ^ 2 : ℕ) ≤ #T := by
      simp only [Fintype.card_fin]
      have h' : (n + n + r) ^ 2 ≤ 100000000000000 * #T := by
        have : n + n + r ≤ 3 * n := by omega
        nlinarith [Nat.pow_le_pow_left this 2]
      unfold ε
      rw [one_div, inv_mul_le_iff₀ (by norm_num)]
      exact_mod_cast h'
    have hlow := (farFromTriangleFree T ht).le_card_cliqueFinset
    rw [card_triangles] at hlow
    simp only [Fintype.card_sum, Fintype.card_fin] at hlow
    have hu : #T ≤ n ^ 2 := by
      rw [hT, sq]
      have hs : #(A \ X) ≤ n := by simpa using card_le_univ (A \ X)
      exact (arcs_le G _ _).trans (Nat.mul_le_mul hs hs)
    have hnR : 1 / triangleRemovalBound ε < (n : ℝ) :=
      hN.trans_le (by exact_mod_cast hn)
    have hpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hnR) (sq_pos_of_pos hpos)
    have hu' : (#T : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hu
    have hl : triangleRemovalBound ε * (n : ℝ) ^ 3 ≤ #T := by
      apply le_trans _ hlow
      gcongr
      exact Nat.le_add_right _ _
    linarith
  have hsmall : arcs G (A ∩ X) A ≤ n * 2 := by
    have hcard : #(A ∩ X) ≤ n := by simpa using card_le_univ (A ∩ X)
    apply le_trans _ (Nat.mul_le_mul_right 2 hcard)
    exact sum_le_card_nsmul _ _ _ fun x hx ↦
      Nat.le_of_lt_succ (mem_filter.mp (mem_inter.mp hx).2).2
  have ht := arcs_trim G A X
  rw [← hT] at ht
  change 1000000000000 * arcs G A A ≤ _
  nlinarith

end Erdos809Five
