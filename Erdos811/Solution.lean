/-
Copyright 2025, 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith

/-!
# The odd-colour construction for Erdős problem 811

We formalize Theorem 3.3 of M. Axenovich and F. C. Clemen,
[Rainbow subgraphs in edge-colored complete graphs](https://arxiv.org/abs/2209.13867).
We use their colouring (1) and the product construction of Lemma 2.2.
A direct count of differences supplies the bounds needed in Lemma 3.2.

In the base graph take a rainbow clique and let `A` be its vertices other than the centre.
For each `b ∈ A`, discard all ordered pairs `(b, a)` for which `a + x = b + b` for some
`x ∈ A`. Doubling is injective, so the only diagonal solution is `a = x = b`. At most
one unordered edge can supply two more endpoints, and none can if the centre is present.
On retained pairs, equality of differences `a - b = c - d` gives `a + d = c + b`.
Both sums represent edges, so the rainbow condition identifies the pairs. Hence at
most `ℓ` pairs remain. In either case the full clique size `t` satisfies `t² ≤ ℓ + 3t`.

In a product, all edges between two fixed blocks have the same colour. A rainbow
clique is therefore contained in a block or projects injectively to a rainbow clique
on the blocks. This preserves the size bound, which excludes the stated floor.

The definitions of balance and rainbow copies and the statement below are adapted from
google-deepmind/formal-conjectures at 685248b9d6c7d694d8f07fa39723ebd7d4c32768,
FormalConjectures/ErdosProblems/811.lean and
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean.
-/

@[expose] public section

open SimpleGraph Finset

namespace AxenovichClemen

/-- Every vertex has the same number of neighbours of each colour. -/
def IsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m

/-- Distinct edges of the source graph have distinct colours. -/
def IsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G)
    (c : G.EdgeLabeling K) : Prop :=
  Function.Injective (c.pullback f)

variable {V W G : Type}

/-- The endpoint formulation lets us work with arbitrary finite sets of vertices. -/
private def Rainbow (c : V → V → G) (s : Finset V) : Prop :=
  ∀ ⦃a b x y⦄, a ∈ s → b ∈ s → x ∈ s → y ∈ s → a ≠ b → x ≠ y →
    c a b = c x y → (a = x ∧ b = y) ∨ (a = y ∧ b = x)

private lemma Rainbow.image {c : V → V → G} {s : Finset V} (h : Rainbow c s)
    [DecidableEq W] (f : V → W) (d : W → W → G)
    (hf : ∀ a ∈ s, ∀ b ∈ s, f a ≠ f b → c a b = d (f a) (f b)) :
    Rainbow d (s.image f) := by
  intro a b x y hai hbi hxi hyi hab hxy heq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hai
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hbi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hxi
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hyi
  rw [← hf a ha b hb hab, ← hf x hx y hy hxy] at heq
  rcases h ha hb hx hy (ne_of_apply_ne f hab) (ne_of_apply_ne f hxy) heq with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

section Base

variable [AddCommGroup G]

/-- Colouring (1). The centre is represented by `none`. -/
private def base : Option G → Option G → G
  | none, none => 0
  | none, some a | some a, none => a + a
  | some a, some b => a + b

private lemma base_symm (x y : Option G) : base x y = base y x := by
  cases x <;> cases y <;> simp [base, add_comm]

variable [DecidableEq G]

/-- If a pair of distinct endpoints sums to twice `b`, this pair is unique.
It cannot occur at all when the centre belongs to the clique. -/
private lemma exceptional_bound (hd : Function.Injective fun a : G ↦ a + a)
    {s : Finset (Option G)} (hs : Rainbow base s)
    (A : Finset G) (hA : ∀ a ∈ A, some a ∈ s) (b : G) (hb : b ∈ A) :
    #{a ∈ A | ∃ x ∈ A, a + x = b + b} ≤ if none ∈ s then 1 else 3 := by
  by_cases he : ∃ a ∈ A, ∃ x ∈ A, a ≠ x ∧ a + x = b + b
  · obtain ⟨a, ha, x, hx, hax, hsum⟩ := he
    have hne : none ∉ s := by
      intro hn
      have h := hs (hA a ha) (hA x hx) hn (hA b hb) (by simpa) (by simp) hsum
      simp at h
    simp only [hne, ↓reduceIte]
    refine le_trans (card_le_card (t := {a, x, b}) ?_) ?_
    · intro y hy
      obtain ⟨hy, z, hz, hyz⟩ := mem_filter.mp hy
      by_cases h : y = z
      · subst z
        exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr (hd hyz)))
      have hu := hs (hA y hy) (hA z hz) (hA a ha) (hA x hx) (by simpa) (by simpa)
        (hyz.trans hsum.symm)
      simp only [Option.some.injEq] at hu
      simp only [mem_insert, mem_singleton]
      exact hu.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr (Or.inl h.1))
    · exact (card_insert_le _ _).trans (by
        have := card_insert_le x ({b} : Finset G)
        simp only [card_singleton] at this
        omega)
  · refine le_trans (card_le_card (t := {b}) ?_) (by split <;> simp)
    intro y hy
    obtain ⟨hy, z, hz, hyz⟩ := mem_filter.mp hy
    have h : y = z := by
      by_contra hne
      exact he ⟨y, hy, z, hz, hne, hyz⟩
    subst z
    exact mem_singleton.mpr (hd hyz)

variable [Fintype G]

/-- In each row `b` discard all endpoints of pairs with midpoint `b`. On the remaining
ordered pairs, the difference `a - b` is injective. -/
private lemma difference_bound (hd : Function.Injective fun a : G ↦ a + a)
    {s : Finset (Option G)} (hs : Rainbow base s)
    (A : Finset G) (hA : ∀ a ∈ A, some a ∈ s) :
    #A ^ 2 ≤ Fintype.card G + #A * (if none ∈ s then 1 else 3) := by
  let P (b a : G) := ∃ x ∈ A, a + x = b + b
  let R (b : G) := A.filter (fun a ↦ ¬ P b a)
  have hcard : #(A.sigma R) ≤ Fintype.card G := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun p : Σ _ : G, G ↦ p.2 - p.1) (fun _ _ ↦ mem_univ _) ?_
    rintro ⟨b, a⟩ hba ⟨d, c⟩ hdc heq
    simp only [Finset.mem_coe, mem_sigma, R, mem_filter] at hba hdc
    obtain ⟨hb, ha, hba⟩ := hba
    obtain ⟨hd', hc, hdc⟩ := hdc
    change a - b = c - d at heq
    have he : a + d = c + b := sub_eq_sub_iff_add_eq_add.mp heq
    have had : a ≠ d := by
      rintro rfl
      exact hdc ⟨b, hb, he.symm⟩
    have hcb : c ≠ b := by
      rintro rfl
      exact hba ⟨d, hd', he⟩
    have h := hs (hA a ha) (hA d hd') (hA c hc) (hA b hb) (by simpa) (by simpa) he
    simp only [Option.some.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hba ⟨a, ha, rfl⟩).elim
  rw [card_sigma] at hcard
  calc
    #A ^ 2 = ∑ _b ∈ A, #A := by simp [sq]
    _ ≤ ∑ b ∈ A, (#(R b) + (if none ∈ s then 1 else 3)) := by
      refine sum_le_sum fun b hb ↦ ?_
      have h := exceptional_bound hd hs A hA b hb
      have ht : #(A.filter (P b)) + #(R b) = #A := card_filter_add_card_filter_not _
      change #(A.filter (P b)) ≤ _ at h
      omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul]
      exact Nat.add_le_add_right hcard _

private lemma base_bound (hd : Function.Injective fun a : G ↦ a + a)
    {s : Finset (Option G)} (hs : Rainbow base s) :
    #s ^ 2 ≤ Fintype.card G + 3 * #s := by
  let A := univ.filter fun a : G ↦ some a ∈ s
  have hA : ∀ a ∈ A, some a ∈ s := by simp [A]
  have h := difference_bound hd hs A hA
  have h' : A.image some = s.erase none := by
    ext x
    cases x <;> simp [A]
  have ha : #A = #(s.erase none) := by
    rw [← h', card_image_of_injective _ (Option.some_injective _)]
  split at h
  next hn =>
    have he : #s = #A + 1 := by rw [ha, card_erase_add_one hn]
    rw [he]
    nlinarith
  next hn =>
    rw [erase_eq_of_notMem hn] at ha
    rw [← ha, mul_comm 3]
    exact h

end Base

/-- Use the multiplicative form of balance to avoid division in the product step. -/
private structure Good [Fintype V] [Fintype G] (c : V → V → G) : Prop where
  symm : ∀ x y, c x y = c y x
  degree : ∀ (x : V) (i : G),
    {y | x ≠ y ∧ c x y = i}.ncard * Fintype.card G + 1 = Fintype.card V
  bound : ∀ s, Rainbow c s → #s ^ 2 ≤ Fintype.card G + 3 * #s

private lemma base_good [AddCommGroup G] [Fintype G]
    (hd : Function.Injective fun a : G ↦ a + a) : Good (base (G := G)) := by
  classical
  refine ⟨base_symm, ?_, fun _ hs ↦ base_bound hd hs⟩
  intro x i
  suffices {y | x ≠ y ∧ base x y = i}.ncard = 1 by simp [this]
  rw [Set.ncard_eq_one]
  cases x with
  | none =>
    obtain ⟨a, rfl⟩ := Finite.injective_iff_surjective.mp hd i
    refine ⟨some a, ?_⟩
    ext y
    cases y <;> simp [base, hd.eq_iff]
  | some a =>
    by_cases h : a + a = i
    · subst i
      refine ⟨none, ?_⟩
      ext y
      cases y <;> simp [base, ne_comm]
    · refine ⟨some (i - a), ?_⟩
      ext y
      cases y with
      | none => simp [base, h]
      | some b =>
        simp only [Set.mem_ofPred_eq, ne_eq, Option.some.injEq, base, Set.mem_singleton_iff]
        rw [eq_sub_iff_add_eq, add_comm b]
        exact and_iff_right_of_imp fun heq hab ↦ h (hab.symm ▸ heq)

section Product

variable [Fintype V] [Fintype W] [Fintype G] [DecidableEq V]
    {c : V → V → G} {d : W → W → G}

/-- Across blocks the outer colour is constant. Inside a block use the inner colour. -/
private def lexColour (c : V → V → G) (d : W → W → G) (x y : V × W) :=
  if x.1 = y.1 then d x.2 y.2 else c x.1 y.1

private lemma lex_degree (hc : Good c) (hd : Good d) (x : V × W) (i : G) :
    {y | x ≠ y ∧ lexColour c d x y = i}.ncard * Fintype.card G + 1 =
      Fintype.card (V × W) := by
  let A := {a | x.1 ≠ a ∧ c x.1 a = i}
  let B := {b | x.2 ≠ b ∧ d x.2 b = i}
  have he : {y | x ≠ y ∧ lexColour c d x y = i} =
      (A ×ˢ Set.univ) ∪ ({x.1} ×ˢ B) := by
    ext y
    by_cases h : x.1 = y.1 <;>
      simp [A, B, lexColour, Prod.ext_iff, h, eq_comm (a := y.1) (b := x.1)]
  have hdis : Disjoint (A ×ˢ (Set.univ : Set W)) ({x.1} ×ˢ B) := by
    rw [Set.disjoint_left]
    exact fun _ ha hb ↦ ha.1.1 hb.1.symm
  rw [he, Set.ncard_union_eq hdis, Set.ncard_prod, Set.ncard_prod, Set.ncard_singleton,
    one_mul, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod]
  have ha : A.ncard * Fintype.card G + 1 = Fintype.card V := hc.degree x.1 i
  have hb : B.ncard * Fintype.card G + 1 = Fintype.card W := hd.degree x.2 i
  rw [← ha, ← hb]
  ring

/-- A rainbow clique either meets each block at most once or lies inside one block. -/
private lemma lex_bound (hc : Good c) (hd : Good d) (s : Finset (V × W))
    (hs : Rainbow (lexColour c d) s) :
    #s ^ 2 ≤ Fintype.card G + 3 * #s := by
  classical
  by_cases hinj : Set.InjOn Prod.fst (↑s : Set (V × W))
  · have h := hs.image Prod.fst c fun x _ y _ hxy ↦ by simp [lexColour, hxy]
    simpa only [card_image_of_injOn hinj] using hc.bound _ h
  · unfold Set.InjOn at hinj
    push Not at hinj
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hinj
    have hblock : ∀ x ∈ s, x.1 = a.1 := by
      intro x hx
      by_contra hxa
      have hxb : x.1 ≠ b.1 := hab ▸ hxa
      have h := hs hx ha hx hb (ne_of_apply_ne Prod.fst hxa) (ne_of_apply_ne Prod.fst hxb)
        (by simp [lexColour, hxb, hab])
      exact h.elim (fun e ↦ hne e.2) (fun e ↦ hne (e.2.trans e.1))
    have he : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 :=
      fun x hx y hy ↦ (hblock x hx).trans (hblock y hy).symm
    have hinj' : Set.InjOn Prod.snd (↑s : Set (V × W)) :=
      fun x hx y hy h ↦ Prod.ext (he x hx y hy) h
    have h := hs.image Prod.snd d fun x hx y hy _ ↦ by simp [lexColour, he x hx y hy]
    simpa only [card_image_of_injOn hinj'] using hd.bound _ h

private lemma lex_good (hc : Good c) (hd : Good d) : Good (lexColour c d) := by
  refine ⟨?_, lex_degree hc hd, lex_bound hc hd⟩
  intro x y
  by_cases h : x.1 = y.1
  · simp [lexColour, h, hd.symm x.2 y.2]
  · simp [lexColour, h, Ne.symm h, hc.symm x.1 y.1]

end Product

private lemma power_good [AddCommGroup G] [Fintype G]
    (hd : Function.Injective fun a : G ↦ a + a) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (c : V → V → G),
      Fintype.card V = (Fintype.card G + 1) ^ k ∧ Good c := by
  classical
  induction k, hk using Nat.le_induction with
  | base => exact ⟨Option G, inferInstance, base, by simp, base_good hd⟩
  | succ k _ ih =>
    obtain ⟨V, inst, c, hV, hc⟩ := ih
    exact ⟨V × Option G, inferInstance, lexColour c base, by simp [hV, pow_succ],
      lex_good hc (base_good hd)⟩

private lemma threshold (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    let m := ⌊Real.sqrt ℓ + 7 / 2⌋₊
    ℓ + 3 * m < m ^ 2 := by
  intro m
  have h : 1 ≤ Real.sqrt ℓ := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast (show 1 ≤ ℓ by omega)
  have hfloor : Real.sqrt ℓ + 7 / 2 < m + (1 : ℝ) := Nat.lt_floor_add_one _
  have hs := mul_self_lt_mul_self (show 0 ≤ Real.sqrt ℓ + 1 by positivity)
    (show Real.sqrt ℓ + 1 < (m : ℝ) - 3 / 2 by linarith)
  have : (ℓ : ℝ) + 3 * m < (m : ℝ) ^ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (ℓ : ℝ) by positivity)]
  exact_mod_cast this

/-- Axenovich and Clemen, Theorem 3.3. For odd `ℓ ≥ 3` there is a balanced
`ℓ`-colouring of the complete graph on `(ℓ + 1)^k` vertices without a rainbow
clique of size `⌊√ℓ + 7/2⌋`. -/
theorem erdos_811.variants.axenovich_clemen (ℓ k : ℕ) (hℓ : 3 ≤ ℓ) (hodd : Odd ℓ) (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin ((ℓ + 1) ^ k)) (Fin ℓ), IsBalanced C ∧
      ∀ f : (⊤ : SimpleGraph (Fin ⌊Real.sqrt ℓ + 7 / 2⌋₊)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  classical
  have : NeZero ℓ := ⟨by omega⟩
  have htwo : IsUnit (2 : ZMod ℓ) := by
    simpa using (ZMod.isUnit_iff_coprime 2 ℓ).mpr hodd.coprime_two_left
  have hd : Function.Injective fun a : ZMod ℓ ↦ a + a := by
    simpa only [two_mul] using htwo.mul_right_injective
  obtain ⟨V, inst, c, hV, hc⟩ := power_good hd k hk
  rw [ZMod.card] at hV
  let e := (Fintype.equivFinOfCardEq hV).symm
  let r := Fintype.equivFinOfCardEq (ZMod.card ℓ)
  let C : TopEdgeLabeling (Fin ((ℓ + 1) ^ k)) (Fin ℓ) :=
    EdgeLabeling.mk (fun x y _ ↦ r (c (e x) (e y))) (fun x y _ ↦ congrArg r (hc.symm _ _))
  refine ⟨C, ?_, ?_⟩
  · intro i x
    let S := {y | e x ≠ y ∧ c (e x) y = r.symm i}
    have he : (C.labelGraph i).neighborSet x = e ⁻¹' S := by
      ext y
      rw [mem_neighborSet, TopEdgeLabeling.labelGraph_adj]
      simp [C, EdgeLabeling.get_mk, S, Equiv.eq_symm_apply]
    have hS : S.ncard * ℓ + 1 = (ℓ + 1) ^ k := by
      simpa only [hV, ZMod.card] using hc.degree (e x) (r.symm i)
    rw [he, Set.ncard_preimage_of_injective_subset_range e.injective
      (by simp [e.surjective.range_eq]), ← hS, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
  · intro f hf
    let m := ⌊Real.sqrt ℓ + 7 / 2⌋₊
    let g : Fin m → V := e ∘ f.toHom
    have hr : Rainbow (fun a b ↦ c (g a) (g b)) univ := by
      intro a b x y _ _ _ _ hab hxy heq
      have ht := hf (a₁ := ⟨s(a, b), hab⟩) (a₂ := ⟨s(x, y), hxy⟩) (congrArg r heq)
      exact Sym2.eq_iff.mp (congrArg Subtype.val ht)
    have h := hc.bound _ (hr.image g c fun _ _ _ _ _ ↦ rfl)
    rw [card_image_of_injective _ (e.injective.comp f.injective), card_univ, Fintype.card_fin,
      ZMod.card] at h
    exact (threshold ℓ hℓ).not_ge h

end AxenovichClemen
