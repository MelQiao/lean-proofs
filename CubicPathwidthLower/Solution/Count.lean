module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace CubicPathwidthLower

/-- Triples of perfect matchings on two copies of the same vertex set. -/
abbrev Triple (V : Type) := Fin 3 → Equiv.Perm V

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each edge is indexed by its colour and its right endpoint. -/
def crossing (p : Triple V) (A B : Finset V) : Finset (Fin 3 × V) :=
  univ.filter fun e ↦ ¬ ((p e.1).symm e.2 ∈ A ↔ e.2 ∈ B)

/-- The generating function with weights 1 for membership and 17 for absence
bounds the number of small subsets without logarithms or rounding. -/
private theorem small_sets (t : ℕ) (h : Fintype.card V = 18 * t) :
    #{s : Finset V | #s ≤ t} ≤ 50 ^ t := by
  let U := (univ : Finset V)
  let S : Finset (Finset V) := {s : Finset V | #s ≤ t}
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 17 ^ (17 * t) by positivity)
  calc
    _ = ∑ _s ∈ S, 17 ^ (17 * t) := by simp [S, mul_comm]
    _ ≤ ∑ s ∈ S, 17 ^ #(U \ s) := by
      refine sum_le_sum fun s hs ↦ Nat.pow_le_pow_right (by decide) ?_
      have hs' := (mem_filter.mp hs).2
      rw [card_sdiff_of_subset (subset_univ s), card_univ, h]
      omega
    _ ≤ ∑ s ∈ U.powerset, 17 ^ #(U \ s) :=
      sum_le_sum_of_subset fun s _ ↦ mem_powerset.mpr (subset_univ s)
    _ = 18 ^ (18 * t) := by
      have H := prod_add (fun _ : V ↦ (1 : ℕ)) (fun _ ↦ 17) U
      simpa [U, h] using H.symm
    _ ≤ _ := by
      rw [pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) t

private theorem exponential_gap (t : ℕ) (ht : 100 ≤ t) :
    (3 * t) ^ 2 * 50 ^ t < 64 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ, pow_succ]
    calc
      _ = ((3 * (t + 1)) ^ 2 * 50) * 50 ^ t := by ring
      _ ≤ ((3 * t) ^ 2 * 64) * 50 ^ t := by
        gcongr ?_ * _
        nlinarith
      _ = (3 * t) ^ 2 * 50 ^ t * 64 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

private theorem enough_cuts (t : ℕ) (ht : 100 ≤ t) :
    2 ^ (6 * t) * 50 ^ t < ((6 * t).choose (3 * t)) ^ 2 := by
  let C := (3 * t).centralBinom
  have hc : 64 ^ t < 3 * t * C := by
    have h := Nat.four_pow_lt_mul_centralBinom (3 * t) (by omega)
    rwa [pow_mul] at h
  rw [show 6 * t = 2 * (3 * t) by omega, ← Nat.centralBinom_eq_two_mul_choose,
    show 2 * (3 * t) = 6 * t by omega, pow_mul]
  apply Nat.lt_of_mul_lt_mul_left (a := (3 * t) ^ 2)
  calc
    _ = 64 ^ t * ((3 * t) ^ 2 * 50 ^ t) := by ring
    _ < 64 ^ t * 64 ^ t := Nat.mul_lt_mul_of_pos_left (exponential_gap t ht) (by positivity)
    _ ≤ (3 * t * C) ^ 2 := by rw [sq]; gcongr
    _ = _ := mul_pow _ _ _

/-- For a fixed cut and fixed crossing edges, each matching's image of A is
determined. Relabeling the right vertices gives equally large fibres for all
triples of images of the appropriate size. -/
private theorem fiber_bound (A B : Finset V) (T : Finset (Fin 3 × V)) :
    (Fintype.card V).choose #A ^ 3 * #{p : Triple V | crossing p A B = T} ≤
      Fintype.card (Triple V) := by
  classical
  let f (p : Triple V) (i : Fin 3) := A.map (p i).toEmbedding
  let S := Fintype.piFinset (fun _ : Fin 3 ↦ powersetCard #A (univ : Finset V))
  let D : Finset (Triple V) := {p | crossing p A B = T}
  have cs : #S = (Fintype.card V).choose #A ^ 3 := by
    simp [S, Fintype.card_piFinset, card_powersetCard]
  rw [← cs]
  change #S * #D ≤ _
  by_cases hd : D.Nonempty
  · obtain ⟨p, hp⟩ := hd
    have hfix (q : Triple V) (hq : q ∈ D) (i : Fin 3) : f q i = f p i := by
      have he := ((mem_filter.mp hq).2).trans (mem_filter.mp hp).2.symm
      ext y
      have hr : (i, y) ∈ crossing q A B ↔ (i, y) ∈ crossing p A B := by rw [he]
      simp only [crossing, mem_filter, mem_univ, true_and] at hr
      simp only [f, mem_map_equiv]
      tauto
    calc
      _ = ∑ _U ∈ S, #D := by simp
      _ ≤ ∑ U ∈ S, #{q : Triple V | f q = U} := by
        refine sum_le_sum fun U hU ↦ ?_
        have hmap (i : Fin 3) : ∃ σ : Equiv.Perm V, (f p i).map σ.toEmbedding = U i := by
          apply Equiv.Perm.exists_map_finset_eq
          rw [(mem_powersetCard.mp (Fintype.mem_piFinset.mp hU i)).2, show #A = #(f p i) from
            (card_map _).symm]
        choose σ hσ using hmap
        apply card_le_card_of_injOn (fun q i ↦ (q i).trans (σ i))
        · intro q hq
          refine mem_filter.mpr ⟨mem_univ _, funext fun i ↦ ?_⟩
          have h := hσ i
          rw [← hfix q hq i] at h
          unfold f at h
          rw [Finset.map_map] at h
          exact h
        · intro q _ r _ he
          funext i
          ext x
          exact (σ i).injective (congrArg (fun a : Triple V ↦ a i x) he)
      _ ≤ _ := by
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_le_univ _
  · simp [not_nonempty_iff_eq_empty.mp hd]

/-- There is a triple for which every cut bisecting the left side crosses
more than t matching edges. Of the P triples, at most 50^t P / K^3 are
bad for each of the K 2^(6t) cuts, where K = choose (6t) (3t). -/
theorem exists_expanding (t : ℕ) (ht : 100 ≤ t) :
    ∃ p : Triple (Fin (6 * t)), ∀ A B, #A = 3 * t → t < #(crossing p A B) := by
  classical
  let W := Fin (6 * t)
  let K := (6 * t).choose (3 * t)
  let P := Fintype.card (Triple W)
  let S : Finset (Finset (Fin 3 × W)) := {s | #s ≤ t}
  let cuts := powersetCard (3 * t) (univ : Finset W) ×ˢ (univ : Finset (Finset W))
  let bad (u : Finset W × Finset W) : Finset (Triple W) :=
    {p | crossing p u.1 u.2 ∈ S}
  have hS : #S ≤ 50 ^ t := small_sets _ (by simp [W]; omega)
  have hc : #cuts = K * 2 ^ (6 * t) := by simp [cuts, K, W, card_powersetCard]
  have hb (u) (hu : u ∈ cuts) : K ^ 3 * #(bad u) ≤ 50 ^ t * P := by
    have ha := (mem_powersetCard.mp (mem_product.mp hu).1).2
    let f := fun p : Triple W ↦ crossing p u.1 u.2
    calc
      _ = ∑ T ∈ S, K ^ 3 * #{p : Triple W | f p = T} := by
        rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
      _ ≤ ∑ _T ∈ S, P := by
        refine sum_le_sum fun T _ ↦ ?_
        have h := fiber_bound u.1 u.2 T
        rw [ha, show Fintype.card W = 6 * t by simp [W]] at h
        exact h
      _ ≤ _ := by simpa using Nat.mul_le_mul_right P hS
  by_contra! hn
  have hcov : (univ : Finset (Triple W)) ⊆ cuts.biUnion bad := by
    intro p _
    obtain ⟨A, B, hA, hB⟩ := hn p
    exact mem_biUnion.mpr ⟨(A, B), mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, hA⟩, mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hB⟩⟩⟩
  have hp : 0 < P := Fintype.card_pos
  have hk : 0 < K := Nat.choose_pos (by omega)
  apply lt_irrefl (K ^ 3 * P)
  calc
    _ ≤ K ^ 3 * ∑ u ∈ cuts, #(bad u) :=
      Nat.mul_le_mul_left _ ((card_univ (α := Triple W)).symm.le.trans
        ((card_le_card hcov).trans card_biUnion_le))
    _ ≤ ∑ _u ∈ cuts, 50 ^ t * P := by
      rw [mul_sum]
      exact sum_le_sum hb
    _ = (2 ^ (6 * t) * 50 ^ t) * (K * P) := by simp [hc]; ring
    _ < K ^ 2 * (K * P) := Nat.mul_lt_mul_of_pos_right (enough_cuts t ht) (by positivity)
    _ = _ := by ring

end CubicPathwidthLower
