/-
Copyright 2026 The Formal Conjectures Authors.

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

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Card

/-!
# The many-colours bound for Cereceda's conjecture

Adapted from google-deepmind/formal-conjectures at
`685248b9d6c7d694d8f07fa39723ebd7d4c32768`, FormalConjectures/Wikipedia/CerecedaConjecture.lean and
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degeneracy.lean.
The definitions and single target are copied into an independent namespace.

[BH19] Nicolas Bousquet and Marc Heinrich,
[A polynomial version of Cereceda's conjecture](https://arxiv.org/abs/1903.05619),
Theorems 1 and 6.
-/

@[expose] public section

open SimpleGraph

namespace CerecedaMany

open scoped Classical in
/-- The neighbours of `v` lying inside `s`. -/
noncomputable def neighborsWithin {V : Type*} (H : SimpleGraph V) (s : Finset V) (v : V) :
    Finset V := s.filter (H.Adj v)

/-- `H` is `r`-degenerate when every induced subgraph has a vertex of degree at most `r`, that is,
every nonempty vertex set contains a vertex with at most `r` neighbours inside it. -/
def IsDegenerate {V : Type*} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (neighborsWithin H s v).card ≤ r

variable {V : Type*}

/-- `α` is a proper colouring of `G`. -/
def IsProper (G : SimpleGraph V) {ℓ : ℕ} (α : V → Fin ℓ) : Prop :=
  ∀ u v, G.Adj u v → α u ≠ α v

/-- The proper colourings `α` and `β` of `G` are joined by at most `m` recolouring steps: there
is a sequence of `m + 1` proper colourings from `α` to `β` in which consecutive colourings differ
at no more than one vertex. -/
def ReachableIn (G : SimpleGraph V) {ℓ : ℕ} (α β : V → Fin ℓ) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → V → Fin ℓ, f 0 = α ∧ f (Fin.last m) = β ∧ (∀ i, IsProper G (f i)) ∧
    ∀ i : Fin m, ∀ u v, f i.castSucc u ≠ f i.succ u → f i.castSucc v ≠ f i.succ v → u = v

/-!
The proof specializes BH19, Lemmas 7–10, to the quadratic range. We count
moves per vertex. A feasible list assignment with at most `2a` colours per
list needs at most `2a` moves per vertex (`small`). For up to `3a` colours,
`grow` makes a set full in blocks of `a` vertices, at cost at most `5a` per
vertex per block. Two such constructions, one transfer and two final
recolourings give `10n + 6a + 5 ≤ 21n` moves per vertex when `1 ≤ a ≤ n`.
For `ℓ ≥ 3n` we use a separate two-pass argument.
-/

open Finset Function
open scoped Classical

variable {ℓ a b : ℕ} {G : SimpleGraph V} {s t : Finset V}
  {L M : V → Finset (Fin ℓ)} {α β γ : V → Fin ℓ} {w z : V → ℕ} {v : V}

/-- Proper list colouring on the active vertices. -/
structure Valid (G : SimpleGraph V) (s : Finset V) (L : V → Finset (Fin ℓ))
    (α : V → Fin ℓ) : Prop where
  mem : ∀ v ∈ s, α v ∈ L v
  adj : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → α x ≠ α y

/-- The subset formulation of the existence of a feasible elimination order. -/
def Feasible (G : SimpleGraph V) (s : Finset V) (L : V → Finset (Fin ℓ)) (a : ℕ) :=
  ∀ t ⊆ s, t.Nonempty → ∃ v ∈ t, (neighborsWithin G t v).card + a + 1 ≤ (L v).card

lemma Feasible.restrict (h : Feasible G s L a) (ht : t ⊆ s) : Feasible G t L a :=
  fun u hu ↦ h u (hu.trans ht)

lemma Valid.restrict (h : Valid G s L α) (ht : t ⊆ s) : Valid G t L α :=
  ⟨fun x hx ↦ h.mem x (ht hx), fun x hx y hy ↦ h.adj x (ht hx) y (ht hy)⟩

noncomputable def tick (v x : V) : ℕ := if x = v then 1 else 0

/-- A sequence on `s`, indexed by the number of moves at each vertex.
All vertices outside `s` keep their initial colour. -/
inductive Trace (G : SimpleGraph V) (s : Finset V) (L : V → Finset (Fin ℓ)) :
    (V → Fin ℓ) → (V → Fin ℓ) → (V → ℕ) → Prop
  | nil {α : V → Fin ℓ} : Valid G s L α → Trace G s L α α 0
  | cons {α β γ : V → Fin ℓ} {w : V → ℕ} {v : V} :
      v ∈ s → Valid G s L α → (∀ x, x ≠ v → α x = β x) →
      Trace G s L β γ w → Trace G s L α γ (tick v + w)

def Moves (G : SimpleGraph V) (s : Finset V) (L : V → Finset (Fin ℓ))
    (α β : V → Fin ℓ) (a : ℕ) :=
  ∃ w, Trace G s L α β w ∧ ∀ v, w v ≤ a

lemma Trace.start (h : Trace G s L α β w) : Valid G s L α := by
  cases h with
  | nil h => exact h
  | cons _ h => exact h

lemma Trace.outside (h : Trace G s L α β w) (hv : v ∉ s) : α v = β v ∧ w v = 0 := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @cons _ _ _ _ x hx _ he _ ih =>
    have hn : v ≠ x := fun h ↦ hv (h.symm ▸ hx)
    exact ⟨(he v hn).trans ih.1, by simp [tick, hn, ih.2]⟩

lemma Trace.append (h : Trace G s L α β w) (k : Trace G s L β γ z) :
    Trace G s L α γ (w + z) := by
  induction h with
  | nil => simpa using k
  | cons hx ha he _ ih =>
    rw [add_assoc]
    exact .cons hx ha he (ih k)

lemma Trace.reverse (h : Trace G s L α β w) : Trace G s L β α w := by
  induction h with
  | nil ha => exact .nil ha
  | @cons _ _ _ w x hx ha he h ih =>
    have hk := ih.append (.cons hx h.start (fun y hy ↦ (he y hy).symm) (.nil ha))
    simpa only [add_zero, add_comm w] using hk

lemma Trace.extend (h : Trace G s L α β w) (ht : s ⊆ t)
    (hk : ∀ δ, Valid G s L δ → (∀ x ∉ s, δ x = α x) → Valid G t M δ) :
    Trace G t M α β w := by
  induction h with
  | nil ha => exact .nil (hk _ ha fun _ _ ↦ rfl)
  | @cons _ _ _ _ x hx ha he _ ih =>
    refine .cons (ht hx) (hk _ ha fun _ _ ↦ rfl) he (ih ?_)
    intro δ hd ho
    refine hk δ hd fun y hy ↦ (ho y hy).trans (he y ?_).symm
    exact fun h ↦ hy (h.symm ▸ hx)

lemma Moves.refl (h : Valid G s L α) : Moves G s L α α a :=
  ⟨0, .nil h, fun _ ↦ Nat.zero_le _⟩

lemma Moves.trans (h : Moves G s L α β a) (k : Moves G s L β γ b) :
    Moves G s L α γ (a + b) := by
  obtain ⟨w, hw, hw'⟩ := h
  obtain ⟨z, hz, hz'⟩ := k
  exact ⟨_, hw.append hz, fun x ↦ Nat.add_le_add (hw' x) (hz' x)⟩

lemma Moves.symm (h : Moves G s L α β a) : Moves G s L β α a := by
  obtain ⟨w, hw, hw'⟩ := h
  exact ⟨_, hw.reverse, hw'⟩

lemma Moves.mono (h : Moves G s L α β a) (hab : a ≤ b) : Moves G s L α β b := by
  obtain ⟨w, hw, hw'⟩ := h
  exact ⟨_, hw, fun x ↦ (hw' x).trans hab⟩

lemma Moves.extend (h : Moves G s L α β a) (ht : s ⊆ t)
    (hk : ∀ δ, Valid G s L δ → (∀ x ∉ s, δ x = α x) → Valid G t M δ) :
    Moves G t M α β a := by
  obtain ⟨w, hw, hw'⟩ := h
  exact ⟨_, hw.extend ht hk, hw'⟩

lemma Moves.outside (h : Moves G s L α β a) (hv : v ∉ s) : α v = β v := by
  obtain ⟨w, hw, _⟩ := h
  exact (hw.outside hv).1

/-! ## Lifting a sequence through one vertex (BH19, Lemma 7)

We average over `a` possible starting colours instead of looking ahead. When a
neighbour takes one of them, a spare colour is available *before* the move.
Replacing the threatened colour costs one move in just one of the `a` sequences.
-/

noncomputable def free (G : SimpleGraph V) (s : Finset V) (L : V → Finset (Fin ℓ))
    (α : V → Fin ℓ) (v : V) := L v \ (neighborsWithin G s v).image α

lemma free_card (hd : (neighborsWithin G s v).card + a + 1 ≤ (L v).card)
    (α : V → Fin ℓ) : a < (free G s L α v).card := by
  have hi : ((neighborsWithin G s v).image α).card ≤ (neighborsWithin G s v).card := card_image_le
  have := le_card_sdiff ((neighborsWithin G s v).image α) (L v)
  unfold free
  omega

lemma Valid.congr (h : Valid G s L α) (he : ∀ x ∈ s, β x = α x) : Valid G s L β where
  mem x hx := by rw [he x hx]; exact h.mem x hx
  adj x hx y hy := by rw [he x hx, he y hy]; exact h.adj x hx y hy

lemma Valid.insert (h : Valid G s L α) (hv : v ∉ s) {c : Fin ℓ}
    (hc : c ∈ free G s L α v) : Valid G (insert v s) L (update α v c) := by
  obtain ⟨hc, ho⟩ := mem_sdiff.mp hc
  have he : ∀ x ∈ s, update α v c x = α x :=
    fun x hx ↦ update_of_ne (fun h : x = v ↦ hv (h ▸ hx)) _ _
  have hn : ∀ x ∈ s, G.Adj v x → c ≠ α x := by
    rintro x hx hax rfl
    exact ho (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hax⟩, rfl⟩)
  constructor
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simpa using hc
    · rw [he x hx]
      exact h.mem x hx
  · intro x hx y hy hadj
    rcases mem_insert.mp hx with hxe | hx
    · subst x
      rcases mem_insert.mp hy with hye | hy
      · subst y
        exact (hadj.ne rfl).elim
      rw [update_self, he y hy]
      exact hn y hy hadj
    rcases mem_insert.mp hy with hye | hy
    · subst y
      rw [he x hx, update_self]
      exact (hn x hx hadj.symm).symm
    · rw [he x hx, he y hy]
      exact h.adj x hx y hy hadj

lemma free_step {x : V} {c : Fin ℓ} (he : ∀ y, y ≠ x → α y = β y)
    (hc : c ∈ free G s L α v) (hn : x ∈ neighborsWithin G s v → c ≠ β x) :
    c ∈ free G s L β v := by
  obtain ⟨hc, ho⟩ := mem_sdiff.mp hc
  refine mem_sdiff.mpr ⟨hc, ?_⟩
  rintro h
  obtain ⟨y, hy, rfl⟩ := mem_image.mp h
  by_cases hyx : y = x
  · subst y
    exact hn hy rfl
  exact ho (mem_image.mpr ⟨y, hy, he y hyx⟩)

lemma tick_sum (s : Finset V) (v : V) : ∑ x ∈ s, tick v x = if v ∈ s then 1 else 0 := by
  simp [tick]

lemma Trace.lift {j : Fin ℓ} (h : Trace G s L α β w) (hv : v ∉ s)
    (hd : (neighborsWithin G s v).card + a + 1 ≤ (L v).card)
    (hb : Valid G (insert v s) L (update β v j)) (T : Finset (Fin ℓ))
    (ht : T ⊆ free G s L α v) (htc : T.card = a) :
    ∃ f : Fin ℓ → ℕ, (∑ c ∈ T, f c) ≤ (∑ x ∈ neighborsWithin G s v, w x) + a ∧
      ∀ c ∈ T, Trace G (insert v s) L (update α v c) (update β v j) (update w v (f c)) := by
  induction h generalizing T with
  | @nil α ha =>
    refine ⟨fun _ ↦ 1, by simp [htc], fun c hc ↦ ?_⟩
    have hw : update (0 : V → ℕ) v 1 = tick v + 0 := by
      funext y
      by_cases hy : y = v <;> simp [tick, hy]
    rw [hw]
    exact .cons (mem_insert_self ..) (ha.insert hv (ht hc))
      (fun y hy ↦ by simp [hy]) (.nil hb)
  | @cons α β γ w x hx ha he h ih =>
    have hxv : x ≠ v := fun e ↦ hv (e ▸ hx)
    have follow : ∀ (c : Fin ℓ) (k : ℕ), c ∈ free G s L α v →
        Trace G (insert v s) L (update β v c) (update γ v j) (update w v k) →
        Trace G (insert v s) L (update α v c) (update γ v j) (update (tick x + w) v k) := by
      intro c k hc hh
      have hw : update (tick x + w) v k = tick x + update w v k := by
        funext y
        by_cases hy : y = v
        · simp [hy, tick, hxv.symm]
        · simp [hy]
      rw [hw]
      refine .cons (mem_insert_of_mem hx) (ha.insert hv hc) ?_ hh
      intro y hy
      by_cases hyv : y = v <;> simp [hyv, he y hy]
    simp only [Pi.add_apply, sum_add_distrib, tick_sum]
    by_cases hit : x ∈ neighborsWithin G s v ∧ β x ∈ T
    · obtain ⟨hn, hc⟩ := hit
      have hsize := free_card hd α
      obtain ⟨d, hda, hdt⟩ := exists_mem_notMem_of_card_lt_card (show T.card <
        (free G s L α v).card by omega)
      have hsub : insert d (T.erase (β x)) ⊆ free G s L β v := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact free_step he hda fun _ h ↦ hdt (h.symm ▸ hc)
        · exact free_step he (ht (mem_erase.mp hy).2) fun _ ↦ (mem_erase.mp hy).1
      have hd' : d ∉ T.erase (β x) := fun h ↦ hdt (mem_erase.mp h).2
      have heq : (insert d (T.erase (β x))).card = a := by
        rw [card_insert_of_notMem hd', card_erase_add_one hc, htc]
      obtain ⟨f, hf, hf'⟩ := ih hb _ hsub heq
      refine ⟨update f (β x) (f d + 1), ?_, ?_⟩
      · rw [sum_insert hd'] at hf
        rw [← sum_erase_add T _ hc, update_self]
        simp only [hn, ↓reduceIte]
        have hs : (∑ y ∈ T.erase (β x), update f (β x) (f d + 1) y) =
            ∑ y ∈ T.erase (β x), f y :=
          sum_congr rfl fun y hy ↦ update_of_ne (mem_erase.mp hy).1 _ _
        rw [hs]
        omega
      · intro c hct
        by_cases heq' : c = β x
        · subst c
          rw [update_self]
          have hw : update (tick x + w) v (f d + 1) =
              tick v + update (tick x + w) v (f d) := by
            funext y
            by_cases hy : y = v <;> simp [hy, tick, Nat.add_comm]
          rw [hw]
          exact .cons (mem_insert_self ..) (ha.insert hv (ht hc)) (fun y hy ↦ by simp [hy])
            (follow d _ hda (hf' d (mem_insert_self ..)))
        · rw [update_of_ne heq']
          exact follow c _ (ht hct) (hf' c (mem_insert_of_mem (mem_erase.mpr ⟨heq', hct⟩)))
    · have hsub : T ⊆ free G s L β v := by
        intro c hc
        exact free_step he (ht hc) fun hn h ↦ hit ⟨hn, h ▸ hc⟩
      obtain ⟨f, hf, hf'⟩ := ih hb T hsub htc
      exact ⟨f, by omega, fun c hc ↦ follow c _ (ht hc) (hf' c hc)⟩

lemma Moves.lift (hv : v ∉ s) (ha : Valid G (insert v s) L α) (hb : Valid G (insert v s) L β)
    (hd : (neighborsWithin G s v).card + a + 1 ≤ (L v).card)
    (hs : (neighborsWithin G s v).card < a)
    (h : Moves G s L α (update β v (α v)) (2 * a)) :
    Moves G (insert v s) L α β (2 * a) := by
  obtain ⟨w, hw, hw'⟩ := h
  obtain ⟨T, -, ht, htc⟩ := exists_subsuperset_card_eq (empty_subset (free G s L α v))
    (Nat.zero_le a) (free_card hd α).le
  have hb' : Valid G (insert v s) L (update (update β v (α v)) v (β v)) := by simpa using hb
  obtain ⟨f, hf, hf'⟩ := hw.lift hv hd hb' T ht htc
  have hsum := sum_le_card_nsmul (neighborsWithin G s v) w _ fun x _ ↦ hw' x
  rw [smul_eq_mul] at hsum
  have hm := Nat.mul_le_mul_right (2 * a) hs
  rw [Nat.succ_mul] at hm
  obtain ⟨c, hc, hfc⟩ : ∃ c ∈ T, f c < 2 * a := by
    by_contra! hno
    have hj := sum_le_sum hno
    rw [sum_const, htc, smul_eq_mul] at hj
    have := hj.trans (hf.trans (Nat.add_le_add_right hsum a))
    omega
  have hh := hf' c hc
  simp only [update_idem, update_eq_self] at hh
  refine ⟨_, .cons (mem_insert_self ..) ha (fun y hy ↦ by simp [hy]) hh, ?_⟩
  intro x
  by_cases hx : x = v
  · simp [hx, tick]
    omega
  · simpa [hx, tick] using hw' x

lemma neighbors_erase (s : Finset V) (v : V) :
    neighborsWithin G (s.erase v) v = neighborsWithin G s v := by
  ext x
  simp only [neighborsWithin, mem_filter, mem_erase]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩

lemma neighbors_lt (hx : v ∈ s) : (neighborsWithin G s v).card < s.card := by
  rw [← neighbors_erase]
  exact (card_filter_le _ _).trans_lt (card_erase_lt_of_mem hx)

/-- The linear bound for a palette of at most `2a` colours. -/
lemma small (h : Feasible G s L a) (hs : ∀ x ∈ s, (L x).card ≤ 2 * a)
    (ha : Valid G s L α) (hb : Valid G s L β) (ho : ∀ x ∉ s, α x = β x) :
    Moves G s L α β (2 * a) := by
  induction s using Finset.strongInductionOn generalizing β with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨v, hv, hd⟩ := h s (Subset.refl _) hne
      have he := erase_subset v s
      have hb' : Valid G (s.erase v) L (update β v (α v)) :=
        (hb.restrict he).congr fun _ hx ↦ update_of_ne (mem_erase.mp hx).1 _ _
      have hm := ih (s.erase v) (erase_ssubset hv) (h.restrict he)
        (fun x hx ↦ hs x (he hx)) (ha.restrict he) hb' (by
          intro x hx
          by_cases heq : x = v
          · simp [heq]
          rw [update_of_ne heq]
          exact ho x fun hy ↦ hx (mem_erase.mpr ⟨heq, hy⟩))
      rw [← neighbors_erase] at hd
      rw [← insert_erase hv] at ha hb ⊢
      have := hs v hv
      exact Moves.lift (notMem_erase _ _) ha hb hd (by omega) hm
    · have e : α = β := funext fun x ↦ ho x (fun hx ↦ hne ⟨x, hx⟩)
      rw [← e]
      exact Moves.refl ha

/-! ## Full sets of colours

For the induction it suffices to retain the consequence of fullness used in BH19.
After deleting the designated colours and their vertices the lists remain feasible.
This avoids keeping a single fixed elimination order. -/

variable {A B : Finset (Fin ℓ)}

noncomputable def rest (s : Finset V) (α : V → Fin ℓ) (A : Finset (Fin ℓ)) :=
  s.filter fun x ↦ α x ∉ A

def drop (L : V → Finset (Fin ℓ)) (A : Finset (Fin ℓ)) := fun x ↦ L x \ A

def Full (G : SimpleGraph V) (s : Finset V) (L : V → Finset (Fin ℓ)) (a : ℕ)
    (α : V → Fin ℓ) (A : Finset (Fin ℓ)) := Feasible G (rest s α A) (drop L A) a

lemma rest_sub : rest s α A ⊆ s := filter_subset _ _

lemma Feasible.enlarge (h : Feasible G s L a) (hl : ∀ x ∈ s, L x ⊆ M x) :
    Feasible G s M a := by
  intro t ht hn
  obtain ⟨v, hv, hd⟩ := h t ht hn
  exact ⟨v, hv, hd.trans (card_le_card (hl v (ht hv)))⟩

lemma neighbors_mono (h : s ⊆ t) : neighborsWithin G s v ⊆ neighborsWithin G t v :=
  filter_subset_filter _ h

lemma Feasible.insert (h : Feasible G s L a)
    (hd : (neighborsWithin G s v).card + a + 1 ≤ (L v).card) :
    Feasible G (insert v s) L a := by
  intro u hu hn
  by_cases hv : v ∈ u
  · refine ⟨v, hv, ?_⟩
    rw [← neighbors_erase]
    have hs : u.erase v ⊆ s := by
      intro x hx
      obtain ⟨he, hx⟩ := mem_erase.mp hx
      exact (mem_insert.mp (hu hx)).resolve_left he
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (card_le_card (neighbors_mono hs)) _) _) hd
  · exact h u (fun x hx ↦ (mem_insert.mp (hu hx)).resolve_left fun e ↦ hv (e ▸ hx)) hn

lemma drop_degree (hd : (neighborsWithin G s v).card + a + 1 ≤ (L v).card)
    (h : L v ∩ B ⊆ (neighborsWithin G s v).image α) :
    (neighborsWithin G (rest s α B) v).card + a + 1 ≤ (drop L B v).card := by
  let U := neighborsWithin G s v
  let W := neighborsWithin G (rest s α B) v
  have hsub : L v ∩ B ⊆ (U \ W).image α := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (h hc)
    refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx, ?_⟩, rfl⟩
    intro hw
    exact (mem_filter.mp (mem_filter.mp hw).1).2 (mem_inter.mp hc).2
  have hc : (L v ∩ B).card ≤ (U \ W).card := (card_le_card hsub).trans card_image_le
  have he : W ⊆ U := neighbors_mono rest_sub
  have heq := card_sdiff_add_card_eq_card he
  have hL := card_sdiff_add_card_inter (L v) B
  change U.card + a + 1 ≤ _ at hd
  change W.card + a + 1 ≤ (L v \ B).card
  omega

lemma greedy (h : Feasible G s L a) (hA : A.card ≤ a) (B : Finset (Fin ℓ))
    (hdis : Disjoint A B) (α : V → Fin ℓ) :
    ∃ β, Valid G s L β ∧ (∀ x ∈ s, β x ∉ A) ∧ Full G s L a β B ∧ ∀ x ∉ s, β x = α x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨v, hv, hd⟩ := h s (Subset.refl _) hn
      let t := s.erase v
      have hv' : v ∉ t := notMem_erase _ _
      obtain ⟨β, hb, hba, hf, ho⟩ := ih t (erase_ssubset hv) (h.restrict (erase_subset _ _))
      rw [← neighbors_erase] at hd
      obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ free G t L β v, c ∉ A ∧
          (c ∉ B → L v ∩ B ⊆ (neighborsWithin G t v).image β) := by
        by_cases he : L v ∩ B ⊆ (neighborsWithin G t v).image β
        · obtain ⟨c, hc, hca⟩ := exists_mem_notMem_of_card_lt_card (hA.trans_lt (free_card hd β))
          exact ⟨c, hc, hca, fun _ ↦ he⟩
        · obtain ⟨c, hc, hnc⟩ := not_subset.mp he
          obtain ⟨hc, hbc⟩ := mem_inter.mp hc
          exact ⟨c, mem_sdiff.mpr ⟨hc, hnc⟩, disjoint_right.mp hdis hbc,
            fun h ↦ (h hbc).elim⟩
      rw [← insert_erase hv]
      refine ⟨update β v c, hb.insert hv' hc, ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · simpa using hca
        · rw [update_of_ne (mem_erase.mp hx).1]
          exact hba x hx
      · have hsub : ∀ x ∈ rest (insert v t) (update β v c) B, x ≠ v → x ∈ rest t β B := by
          intro x hx he
          obtain ⟨hs, hb⟩ := mem_filter.mp hx
          rw [update_of_ne he] at hb
          exact mem_filter.mpr ⟨(mem_insert.mp hs).resolve_left he, hb⟩
        unfold Full at hf ⊢
        by_cases hbc : c ∈ B
        · apply hf.restrict
          intro x hx
          apply hsub x hx
          rintro rfl
          exact (mem_filter.mp hx).2 (by simpa using hbc)
        · apply (hf.insert (drop_degree hd (hcb hbc))).restrict
          intro x hx
          by_cases hxv : x = v
          · exact mem_insert.mpr (.inl hxv)
          exact mem_insert_of_mem (hsub x hx hxv)
      · intro x hx
        rw [update_of_ne (show x ≠ v from fun he ↦ hx (mem_insert.mpr (.inl he)))]
        exact ho x fun h ↦ hx (mem_insert_of_mem h)
    · have he := not_nonempty_iff_eq_empty.mp hn
      subst s
      exact ⟨α, ⟨by simp, by simp⟩, by simp, by simp [Full, rest, Feasible], fun _ _ ↦ rfl⟩

/-- Any order works when the two endpoint colourings have no cross-conflicts. -/
lemma patch (ha : Valid G s L α) (hb : Valid G s L β)
    (ho : ∀ x ∉ s, α x = β x) (hc : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → α x ≠ β y) :
    Moves G s L α β 1 := by
  suffices ∀ t ⊆ s, (∀ x ∉ t, α x = β x) →
      ∃ w, Trace G s L α β w ∧ ∀ x, w x ≤ if x ∈ t then 1 else 0 by
    obtain ⟨w, hw, hw'⟩ := this s (Subset.refl _) ho
    exact ⟨w, hw, fun x ↦ (hw' x).trans (by split <;> decide)⟩
  intro t
  induction t using Finset.induction_on generalizing α with
  | empty =>
    intro _ he
    have h : α = β := funext fun x ↦ he x (notMem_empty _)
    subst β
    exact ⟨0, .nil ha, by simp⟩
  | @insert v t hv ih =>
    intro ht he
    have hvs := ht (mem_insert_self ..)
    let δ := update α v (β v)
    have hd : Valid G s L δ := by
      constructor
      · intro x hx
        by_cases h : x = v
        · simpa [δ, h] using hb.mem v hvs
        simpa [δ, h] using ha.mem x hx
      · intro x hx y hy hadj
        by_cases h : x = v
        · subst x
          simpa [δ, hadj.ne.symm] using (hc y hy v hx hadj.symm).symm
        by_cases h' : y = v
        · subst y
          simpa [δ, h] using hc x hx v hy hadj
        simpa [δ, h, h'] using ha.adj x hx y hy hadj
    have hdc : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → δ x ≠ β y := by
      intro x hx y hy hadj
      by_cases h : x = v
      · subst x
        simpa [δ] using hb.adj v hx y hy hadj
      simpa [δ, h] using hc x hx y hy hadj
    have hdo : ∀ x ∉ t, δ x = β x := by
      intro x hx
      by_cases h : x = v
      · simp [δ, h]
      simpa [δ, h] using he x (by simp [h, hx])
    obtain ⟨w, hw, hw'⟩ := ih hd
      (fun x hx ↦ hdo x (fun h ↦ hx (ht (mem_insert_of_mem h)))) hdc ((subset_insert ..).trans ht) hdo
    refine ⟨_, .cons hvs ha (fun x hx ↦ by simp [δ, hx]) hw, ?_⟩
    intro x
    have hi := hw' x
    by_cases h : x = v
    · subst x
      simp [hv] at hi
      simp [tick, hi]
    simpa [tick, h] using hi

lemma Valid.join (ha : Valid G s L α) (hb : Valid G t L β)
    (he : ∀ x ∉ t, β x = α x) (hc : ∀ x ∈ t, ∀ y ∈ s, y ∉ t → G.Adj x y → β x ≠ α y) :
    Valid G s L β := by
  constructor
  · intro x hx
    by_cases h : x ∈ t
    · exact hb.mem x h
    rw [he x h]
    exact ha.mem x hx
  · intro x hx y hy hadj
    by_cases h : x ∈ t
    · by_cases k : y ∈ t
      · exact hb.adj x h y k hadj
      rw [he y k]
      exact hc x h y hy k hadj
    rw [he x h]
    by_cases k : y ∈ t
    · exact (hc y k x hx h hadj.symm).symm
    rw [he y k]
    exact ha.adj x hx y hy hadj

lemma Valid.of_drop (h : Valid G s (drop L A) α) : Valid G s L α :=
  ⟨fun x hx ↦ (mem_sdiff.mp (h.mem x hx)).1, h.adj⟩

lemma mem_of_not_rest (hx : v ∈ s) (ho : v ∉ rest s α A) : α v ∈ A :=
  Classical.byContradiction fun hn ↦ ho (mem_filter.mpr ⟨hx, hn⟩)

lemma Valid.join_rest (ha : Valid G s L α) (hb : Valid G (rest s α A) (drop L A) β)
    (he : ∀ x ∉ rest s α A, β x = α x) : Valid G s L β := by
  refine ha.join hb.of_drop he ?_
  intro x hx y hy ho _ h
  exact (mem_sdiff.mp (hb.mem x hx)).2 (h.symm ▸ mem_of_not_rest hy ho)

lemma Moves.finish (h : Moves G s L α β a) : Valid G s L β := by
  obtain ⟨_, hw, _⟩ := h.symm
  exact hw.start

/-- From a full set we can reach any colouring that avoids the set. -/
lemma clear_full (hf : Full G s L a α A) (hA : A.card = a) (hk : ℓ ≤ 3 * a)
    (ha : Valid G s L α) (hb : Valid G s L β) (hba : ∀ x ∈ s, β x ∉ A)
    (ho : ∀ x ∉ s, α x = β x) : Moves G s L α β (2 * a + 1) := by
  let t := rest s α A
  let δ := fun x ↦ if x ∈ t then β x else α x
  have he : ∀ x ∉ t, δ x = α x := by intro x hx; simp [δ, hx]
  have hei : ∀ x ∈ t, δ x = β x := by intro x hx; simp [δ, hx]
  have ht : t ⊆ s := rest_sub
  have hs : ∀ x ∈ t, (drop L A x).card ≤ 2 * a := by
    intro x _
    have hsub : drop L A x ⊆ univ \ A := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    have hi := card_sdiff_add_card_eq_card (subset_univ A)
    rw [card_univ, Fintype.card_fin] at hi
    exact (card_le_card hsub).trans (by omega)
  have ha' : Valid G t (drop L A) α := ⟨fun x hx ↦
    mem_sdiff.mpr ⟨ha.mem x (ht hx), (mem_filter.mp hx).2⟩, (ha.restrict ht).adj⟩
  have hb' : Valid G t (drop L A) β := ⟨fun x hx ↦
    mem_sdiff.mpr ⟨hb.mem x (ht hx), hba x (ht hx)⟩, (hb.restrict ht).adj⟩
  have h := small hf hs ha' (hb'.congr hei) (fun x hx ↦ (he x hx).symm)
  have h' : Moves G s L α δ (2 * a) := h.extend ht fun _ hd ho ↦ ha.join_rest hd ho
  refine h'.trans (patch h'.finish hb (fun x hx ↦ (he x fun h ↦ hx (ht h)).trans (ho x hx)) ?_)
  intro x hx y hy hadj
  by_cases hxt : x ∈ t
  · rw [hei x hxt]
    exact hb.adj x hx y hy hadj
  rw [he x hxt]
  exact fun h ↦ hba y hy (h ▸ mem_of_not_rest hx hxt)

lemma fresh_patch (ha : Valid G s L α) (ht : t ⊆ s) (hb : Valid G t L β)
    (he : ∀ x ∉ t, β x = α x) (hba : ∀ x ∈ t, β x ∈ A)
    (haa : ∀ x ∈ s, α x ∉ A) : Moves G s L α β 1 := by
  have h : ∀ x ∈ t, ∀ y ∈ s, β x ≠ α y :=
    fun x hx y hy e ↦ haa y hy (e ▸ hba x hx)
  refine patch ha (ha.join hb he fun x hx y hy _ _ ↦ h x hx y hy)
    (fun x hx ↦ (he x (fun k ↦ hx (ht k))).symm) ?_
  intro x hx y hy hadj
  by_cases k : y ∈ t
  · exact (h y k x hx).symm
  rw [he y k]
  exact ha.adj x hx y hy hadj

lemma promote (h : Feasible G s L a) (ha : Valid G s L α) (hab : ∀ x ∈ s, α x ∉ B) :
    ∃ β, Moves G s L α β 1 ∧ Full G s L a β B := by
  obtain ⟨γ, hg, -, hf, -⟩ := greedy (A := ∅) h (Nat.zero_le _) B (by simp) α
  let t := s.filter fun x ↦ γ x ∈ B
  let β := fun x ↦ if x ∈ t then γ x else α x
  have ht : t ⊆ s := filter_subset _ _
  have he : ∀ x ∈ t, β x = γ x := by intro x hx; simp [β, hx]
  have hb : ∀ x ∈ t, β x ∈ B := fun x hx ↦ (he x hx).symm ▸ (mem_filter.mp hx).2
  refine ⟨β, fresh_patch ha ht ((hg.restrict ht).congr he) ?_ hb hab, ?_⟩
  · intro x hx
    simp [β, hx]
  · unfold Full at hf ⊢
    apply hf.restrict
    intro x hx
    obtain ⟨hs, hn⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs, fun h ↦ hn (hb x (mem_filter.mpr ⟨hs, h⟩))⟩

/-- Transfer fullness to any requested palette (BH19, Lemma 8).
In the middle step the new colours all belong to the unused palette `A`,
so each vertex can jump directly to its new colour. -/
lemma transfer (h : Feasible G s L a) (ha : Valid G s L α) (hf : Full G s L a α A)
    (hA : A.card = a) (hB : B.card = a) (hk : ℓ ≤ 3 * a) :
    ∃ β, Moves G s L α β (2 * a + 3) ∧ Full G s L a β B := by
  let C := univ \ (A ∪ B)
  have hdis : Disjoint A C := disjoint_left.mpr fun _ hx hy ↦
    (mem_sdiff.mp hy).2 (mem_union_left _ hx)
  obtain ⟨γ, hg, hga, hfg, hgo⟩ := greedy h hA.le C hdis α
  have hm := clear_full hf hA hk ha hg hga (fun x hx ↦ (hgo x hx).symm)
  obtain ⟨δ, hd, hdb, -, hdo⟩ := greedy hfg hB.le ∅ (by simp) γ
  have hda : ∀ x ∈ rest s γ C, δ x ∈ A := by
    intro x hx
    by_contra hn
    exact (mem_sdiff.mp (hd.mem x hx)).2
      (mem_sdiff.mpr ⟨mem_univ _, fun hu ↦ (mem_union.mp hu).elim hn (hdb x hx)⟩)
  have hm' := fresh_patch hg rest_sub hd.of_drop hdo hda hga
  have hdb' : ∀ x ∈ s, δ x ∉ B := by
    intro x hx
    by_cases ht : x ∈ rest s γ C
    · exact hdb x ht
    rw [hdo x ht]
    exact fun hb ↦ (mem_sdiff.mp (mem_of_not_rest hx ht)).2 (mem_union_right _ hb)
  obtain ⟨β, hm'', hf'⟩ := promote h hm'.finish hdb'
  exact ⟨β, (hm.trans hm').trans hm'', hf'⟩

/-! ## Growing a full set by blocks (BH19, Lemma 9) -/

/-- Lists on the remaining vertices when the colours on `t` are held fixed. -/
noncomputable def block (G : SimpleGraph V) (t : Finset V) (L : V → Finset (Fin ℓ))
    (α : V → Fin ℓ) := fun x ↦ L x \ (neighborsWithin G t x).image α

lemma suffix (h : Feasible G s L a) (hb : b ≤ s.card) (α : V → Fin ℓ) :
    ∃ t ⊆ s, t.card = b ∧ Feasible G (s \ t) (block G t L α) a := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : b = s.card
    · exact ⟨s, Subset.refl _, he.symm, by simp [Feasible]⟩
    have hn : s.Nonempty := card_pos.mp (by omega)
    obtain ⟨v, hv, hd⟩ := h s (Subset.refl _) hn
    obtain ⟨t, ht, htc, hf⟩ := ih (s.erase v) (erase_ssubset hv)
      (h.restrict (erase_subset _ _)) (by rw [card_erase_of_mem hv]; omega)
    refine ⟨t, ht.trans (erase_subset _ _), htc, ?_⟩
    have hsub : s \ t ⊆ insert v (s.erase v \ t) := by
      intro x hx
      obtain ⟨hs, ht⟩ := mem_sdiff.mp hx
      by_cases h : x = v
      · exact mem_insert.mpr (.inl h)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h, hs⟩, ht⟩)
    apply Feasible.restrict _ hsub
    apply hf.insert
    have hle : neighborsWithin G (s.erase v \ t) v ⊆
        neighborsWithin G s v \ neighborsWithin G t v := by
      intro x hx
      obtain ⟨hx, ha⟩ := mem_filter.mp hx
      obtain ⟨hx, ht⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_erase.mp hx).2, ha⟩,
        fun h ↦ ht (mem_filter.mp h).1⟩
    have hl := card_le_card hle
    have heq := card_sdiff_add_card_eq_card
      (neighbors_mono (G := G) (v := v) (ht.trans (erase_subset _ _)))
    have hi : ((neighborsWithin G t v).image α).card ≤ (neighborsWithin G t v).card := card_image_le
    have := le_card_sdiff ((neighborsWithin G t v).image α) (L v)
    unfold block
    omega

lemma Valid.block (ha : Valid G s L α) (ht : t ⊆ s) :
    Valid G (s \ t) (CerecedaMany.block G t L α) α := by
  refine ⟨?_, (ha.restrict sdiff_subset).adj⟩
  intro x hx
  have hs := (mem_sdiff.mp hx).1
  refine mem_sdiff.mpr ⟨ha.mem x hs, ?_⟩
  intro h
  obtain ⟨y, hy, he⟩ := mem_image.mp h
  obtain ⟨hy, hadj⟩ := mem_filter.mp hy
  exact ha.adj x hs y (ht hy) hadj he.symm

lemma unblock (ha : Valid G s L α) (h : Moves G (s \ t) (block G t L α) α β a) :
    Moves G s L α β a := by
  apply h.extend sdiff_subset
  intro δ hd he
  have hd' : Valid G (s \ t) L δ := ⟨fun x hx ↦ (mem_sdiff.mp (hd.mem x hx)).1, hd.adj⟩
  refine ha.join hd' he ?_
  intro x hx y hy hn hadj heq
  have hyt : y ∈ t := Classical.byContradiction fun ho ↦ hn (mem_sdiff.mpr ⟨hy, ho⟩)
  exact (mem_sdiff.mp (hd.mem x hx)).2 (mem_image.mpr
    ⟨y, mem_filter.mpr ⟨hyt, hadj⟩, heq.symm⟩)

lemma grow (h : Feasible G s L a) (ha : Valid G s L α) (hp : 0 < a)
    (hl : a ≤ ℓ) (hk : ℓ ≤ 3 * a) :
    ∃ β A, Moves G s L α β (5 * s.card) ∧ A.card = a ∧ Full G s L a β A := by
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    have hu : a ≤ (univ : Finset (Fin ℓ)).card := by simpa using hl
    by_cases hs : s.card ≤ a
    · obtain ⟨A, hA, -, hc⟩ := exists_subsuperset_card_eq (subset_univ (s.image α))
        (card_image_le.trans hs) hu
      have he : rest s α A = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hx, hn⟩ := mem_filter.mp hx
        exact hn (hA (mem_image_of_mem _ hx))
      exact ⟨α, A, Moves.refl ha, hc, by simp [Full, he, Feasible]⟩
    obtain ⟨t, ht, hc, hf⟩ := suffix h (le_of_not_ge hs) α
    have he := card_sdiff_add_card_eq_card ht
    have hlt : s \ t ⊂ s := ⟨sdiff_subset, fun h ↦ by have := card_le_card h; omega⟩
    obtain ⟨γ, A, hm, hA, hg⟩ := ih (s \ t) hlt hf (ha.block ht)
    obtain ⟨B, hB, -, hbc⟩ := exists_subsuperset_card_eq (subset_univ (t.image α))
      (card_image_le.trans hc.le) hu
    obtain ⟨β, hm', hb⟩ := transfer hf hm.finish hg hA hbc hk
    have hm'' := hm.trans hm'
    refine ⟨β, B, (unblock ha hm'').mono (by omega), hbc, ?_⟩
    unfold Full at hb ⊢
    have hsub : rest s β B ⊆ rest (s \ t) β B := by
      intro x hx
      obtain ⟨hs, hn⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs, ?_⟩, hn⟩
      intro hxt
      have he := hm''.outside (v := x) (fun h ↦ (mem_sdiff.mp h).2 hxt)
      exact hn (he ▸ hB (mem_image_of_mem _ hxt))
    exact (hb.restrict hsub).enlarge fun _ _ ↦ sdiff_subset_sdiff sdiff_subset (Subset.refl _)

/-! ## The common target and the quadratic bound -/

lemma meet [Fintype V] (h : Feasible G univ L a) (ha : Valid G univ L α)
    (hb : Valid G univ L β) (hp : 0 < a) (hl : a ≤ ℓ) (hk : ℓ ≤ 3 * a)
    (hn : a ≤ Fintype.card V) : Moves G univ L α β (21 * Fintype.card V) := by
  obtain ⟨α', A, hm, hA, hf⟩ := grow h ha hp hl hk
  obtain ⟨β', B, hm', hB, hf'⟩ := grow h hb hp hl hk
  obtain ⟨β'', hm'', hf''⟩ := transfer h hm'.finish hf' hB hA hk
  obtain ⟨γ, hg, hga, -, -⟩ := greedy h hA.le ∅ (by simp) α
  have h₁ := clear_full hf hA hk hm.finish hg hga (by simp)
  have h₂ := clear_full hf'' hA hk hm''.finish hg hga (by simp)
  apply ((hm.trans h₁).trans ((hm'.trans hm'').trans h₂).symm).mono
  rw [card_univ]
  omega

/-- When the palette is very large, a third colouring can avoid both endpoints. -/
lemma abundant [Fintype V] (h : Feasible G univ L (2 * Fintype.card V))
    (ha : Valid G univ L α) (hb : Valid G univ L β) :
    Moves G univ L α β 2 := by
  let A := univ.image α ∪ univ.image β
  have hc : A.card ≤ 2 * Fintype.card V := by
    refine (card_union_le _ _).trans ?_
    rw [two_mul, ← card_univ]
    exact Nat.add_le_add card_image_le card_image_le
  obtain ⟨γ, hg, hga, -, -⟩ := greedy h hc ∅ (by simp) α
  have hm := patch ha hg (by simp) (fun x hx y hy _ he ↦
    hga y hy (he ▸ mem_union_left _ (mem_image_of_mem _ hx)))
  have hm' := patch hb hg (by simp) (fun x hx y hy _ he ↦
    hga y hy (he ▸ mem_union_right _ (mem_image_of_mem _ hx)))
  exact hm.trans hm'.symm

lemma Trace.reach [Fintype V] (h : Trace G univ L α β w)
    (m : ℕ) (hm : ∑ x, w x ≤ m) : ReachableIn G α β m := by
  have proper : ∀ δ, Valid G univ L δ → IsProper G δ :=
    fun _ hd x y ↦ hd.adj x (mem_univ _) y (mem_univ _)
  induction h generalizing m with
  | nil ha =>
    exact ⟨fun _ ↦ _, rfl, rfl, fun _ ↦ proper _ ha, fun _ _ _ h ↦ (h rfl).elim⟩
  | @cons α β γ w v hv ha he h ih =>
    simp only [Pi.add_apply, sum_add_distrib, tick_sum, hv, ↓reduceIte] at hm
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨f, h₀, h₁, hf, hs⟩ := ih m (by omega)
      let g : Fin (m + 1 + 1) → V → Fin ℓ := Fin.cons α f
      have hgs : ∀ i : Fin (m + 1), g i.succ = f i := fun i ↦ Fin.cons_succ ..
      refine ⟨g, rfl, (hgs (Fin.last m)).trans h₁, ?_, ?_⟩
      · intro i
        refine Fin.cases (proper α ha) ?_ i
        intro j
        rw [hgs]
        exact hf j
      · intro i
        refine Fin.cases ?_ ?_ i
        · change ∀ x y, α x ≠ g (Fin.succ 0) x → α y ≠ g (Fin.succ 0) y → x = y
          rw [hgs, h₀]
          intro x y hx hy
          have hxv : x = v := Classical.byContradiction fun hn ↦ hx (he x hn)
          have hyv : y = v := Classical.byContradiction fun hn ↦ hy (he y hn)
          exact hxv.trans hyv.symm
        · intro j
          rw [← Fin.succ_castSucc, hgs, hgs]
          exact hs j

lemma Moves.reach [Fintype V] (h : Moves G univ L α β a)
    (m : ℕ) (hm : Fintype.card V * a ≤ m) : ReachableIn G α β m := by
  obtain ⟨w, hw, he⟩ := h
  have hs := sum_le_card_nsmul univ w a (fun x _ ↦ he x)
  rw [card_univ, smul_eq_mul] at hs
  exact hw.reach m (hs.trans hm)

/--
Bousquet and Heinrich [BH19, Theorem 1] proved that $O(n^2)$ recolouring steps suffice when the
number $\ell$ of colours is at least $(3d+3)/2$. The constant is uniform: it depends on neither
$d$ nor $\ell$.
-/
theorem cereceda_conjecture.variants.many_colours :
    ∃ C : ℕ, ∀ d ℓ : ℕ, 3 * d + 3 ≤ 2 * ℓ → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsDegenerate G d → ∀ α β : Fin n → Fin ℓ, IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ 2) := by
  refine ⟨21, ?_⟩
  intro d ℓ hk n G hd α β ha hb
  let L : Fin n → Finset (Fin ℓ) := fun _ ↦ univ
  have va : Valid G univ L α := ⟨fun _ _ ↦ mem_univ _, fun x _ y _ ↦ ha x y⟩
  have vb : Valid G univ L β := ⟨fun _ _ ↦ mem_univ _, fun x _ y _ ↦ hb x y⟩
  by_cases hl : 3 * n ≤ ℓ
  · have hf : Feasible G univ L (2 * Fintype.card (Fin n)) := by
      intro t _ hn
      obtain ⟨x, hx⟩ := hn
      refine ⟨x, hx, ?_⟩
      have hle : (neighborsWithin G t x).card < n := by
        exact (neighbors_lt hx).trans_le (by simpa using card_le_univ t)
      simp only [L, card_univ, Fintype.card_fin]
      omega
    apply (abundant hf va vb).reach
    rw [Fintype.card_fin]
    have h : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
    omega
  · let a := min n (ℓ - d - 1)
    have hf : Feasible G univ L a := by
      intro t _ hn
      obtain ⟨x, hx, hle⟩ := hd t hn
      refine ⟨x, hx, ?_⟩
      simp only [L, card_univ, Fintype.card_fin]
      unfold a
      omega
    have hn : a ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact min_le_left _ _
    apply (meet hf va vb (by unfold a; omega) (by unfold a; omega) (by unfold a; omega) hn).reach
    rw [Fintype.card_fin]
    exact le_of_eq (by ring)

end CerecedaMany
