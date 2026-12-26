module

public import Solution.Common

/-!
A cycle a-x-d-y-b-a forces two different colours in row d, and separates row d from
the edges incident to a. A pair of internal edges therefore consumes two entire rows.
Many internal edges incident to one vertex force an entire rectangle of different colours.
-/

@[expose] public section

namespace Erdos809Five

open Finset SimpleGraph

variable {n r : ℕ} {G : SimpleGraph (Fin n)} (P : Paint G r)
  {a b d x y : Fin n}

/-- Six comparisons needed from a five-cycle in the given order. -/
lemma Paint.row (P : Paint G r) (ab : G.Adj a b) (ad : a ≠ d) (bd : b ≠ d)
    (ax : G.Adj a x) (dx : G.Adj d x) (dy : G.Adj d y) (by' : G.Adj b y)
    (bx : b ≠ x) (ay : a ≠ y) (xy : x ≠ y) :
    P.col d x ≠ P.col d y ∧ P.col a x ≠ P.col d x ∧ P.col a x ≠ P.col d y ∧
    P.col a b ≠ P.col d x ∧ P.col a b ≠ P.col a x ∧ P.col a x ≠ P.col b y := by
  have h₁ := P.rainbow ax dx.symm dy by'.symm ab.symm ad xy bd.symm ay.symm bx
  have h₂ := P.rainbow dx.symm dy by'.symm ab.symm ax xy bd.symm ay.symm bx ad
  have h₃ := P.rainbow ab.symm ax dx.symm dy by'.symm bx ad xy bd.symm ay.symm
  have h₄ := P.rainbow by'.symm ab.symm ax dx.symm dy ay.symm bx ad xy bd.symm
  rw [P.symm x d] at h₁ h₂ h₃
  rw [P.symm b a] at h₃
  rw [P.symm y b] at h₄
  exact ⟨h₂.1, h₁.1, h₁.2, h₃.2, h₃.1, h₄.2.symm⟩

private lemma row_pair {X : Finset (Fin n)} (hs : 2 ≤ #X) (ab : G.Adj a b)
    (ad : a ≠ d) (bd : b ≠ d) (ha : ∀ x ∈ X, G.Adj a x)
    (hb : ∀ x ∈ X, G.Adj b x) (hd : ∀ x ∈ X, G.Adj d x)
    (hx : x ∈ X) (hy : y ∈ X) :
    (P.col d x = P.col d y → x = y) ∧ P.col a x ≠ P.col d y := by
  by_cases h : x = y
  · subst y
    obtain ⟨z, hz, hn⟩ := exists_mem_notMem_of_card_lt_card
      (show #({x} : Finset (Fin n)) < #X by simp; omega)
    exact ⟨fun _ ↦ rfl, (P.row ab ad bd (ha x hx) (hd x hx) (hd z hz) (hb z hz)
      (hb x hx).ne (ha z hz).ne (Ne.symm (mt mem_singleton.mpr hn))).2.1⟩
  have t := P.row ab ad bd (ha x hx) (hd x hx) (hd y hy) (hb y hy)
    (hb x hx).ne (ha y hy).ne h
  exact ⟨fun he ↦ (t.1 he).elim, t.2.2.1⟩

include P in
/-- Every selected row has a witness edge joining two other vertices, one of them any
specified different row. This forces injectivity on the whole rectangle. -/
lemma rectangle {T X : Finset (Fin n)} (ht : 2 ≤ #T) (hs : 2 ≤ #X)
    (hc : ∀ a ∈ T, ∀ x ∈ X, G.Adj a x)
    (hw : ∀ a ∈ T, ∀ d ∈ T, a ≠ d → ∃ b, G.Adj a b ∧ b ≠ d ∧ ∀ x ∈ X, G.Adj b x) :
    #T * #X ≤ r := by
  rw [← card_product, ← Fintype.card_fin r, ← card_univ]
  refine card_le_card_of_injOn (fun p ↦ P.col p.1 p.2) (fun _ _ ↦ mem_univ _) ?_
  rintro ⟨a, x⟩ hx ⟨d, y⟩ hy h
  obtain ⟨ha, hx⟩ := mem_product.mp hx
  obtain ⟨hd, hy⟩ := mem_product.mp hy
  by_cases had : a = d
  · subst a
    obtain ⟨u, hu, hn⟩ := exists_mem_notMem_of_card_lt_card
      (show #({d} : Finset (Fin n)) < #T by simp; omega)
    have hud := mt mem_singleton.mpr hn
    obtain ⟨b, ub, bd, hb⟩ := hw u hu d hd hud
    have e := (row_pair P hs ub hud bd (hc u hu) hb (hc d hd) hx hy).1 h
    exact Prod.ext rfl e
  obtain ⟨b, ab, bd, hb⟩ := hw a ha d hd had
  exact ((row_pair P hs ab had bd (hc a ha) hb (hc d hd) hx hy).2 h).elim

variable [DecidableRel G.Adj]

/-- Missing neighbours in B. -/
def holes (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) (a : Fin n) :=
  B.filter fun x ↦ ¬ G.Adj a x

lemma defect (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A B : Finset (Fin n)) :
    arcs G A B + ∑ x ∈ A, #(holes G B x) = #A * #B := by
  rw [arcs, ← sum_add_distrib]
  simp [deg, holes, card_filter_add_card_filter_not]

lemma common (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {T B Y : Finset (Fin n)}
    (hy : Y ⊆ B) {k : ℕ} (hk : ∀ a ∈ T, #(holes G B a) ≤ k) :
    ∃ X ⊆ Y, #Y ≤ #X + #T * k ∧ ∀ a ∈ T, ∀ x ∈ X, G.Adj a x := by
  let U := T.biUnion (holes G B)
  refine ⟨Y \ U, sdiff_subset, ?_, ?_⟩
  · have hu : #U ≤ #T * k := card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hk)
    have hi : #(Y ∩ U) ≤ #U := card_le_card inter_subset_right
    have := card_sdiff_add_card_inter Y U
    omega
  · intro a ha x hx
    obtain ⟨hx, hu⟩ := mem_sdiff.mp hx
    exact by_contra fun hn ↦ hu (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hy hx, hn⟩⟩)

include P
/-- Two different internal edges with almost complete rows force too many colours. -/
private lemma two_rows (hr : r ≤ n / 2 + 2) (hn : 10000 ≤ n)
    {B : Finset (Fin n)} (hs : 45 * n ≤ 100 * #B) {e : Fin n}
    (ab : G.Adj a b) (de : G.Adj d e) (ad : a ≠ d) (bd : b ≠ d) (ea : e ≠ a)
    (ha : #(holes G B a) ≤ n / 50) (hb : #(holes G B b) ≤ n / 50)
    (hd : #(holes G B d) ≤ n / 50) (he : #(holes G B e) ≤ n / 50) : False := by
  let S : Finset (Fin n) := {a, b, d, e}
  have hS : #S ≤ 4 := by
    have h := card_insert_le a ({b, d, e} : Finset (Fin n))
    have h' := card_insert_le b ({d, e} : Finset (Fin n))
    have h'' := card_le_two (a := d) (b := e)
    unfold S
    omega
  obtain ⟨X, _, hX, h⟩ := common G (T := S) (k := n / 50) (Subset.refl B)
    (by simp [S, ha, hb, hd, he])
  have hs' := Nat.mul_le_mul_right (n / 50) hS
  have ha' := h a (by simp [S])
  have hb' := h b (by simp [S])
  have hd' := h d (by simp [S])
  have he' := h e (by simp [S])
  have h2 : #({a, d} : Finset (Fin n)) = 2 := card_pair ad
  have hcard := rectangle P (T := {a, d}) h2.ge (show 2 ≤ #X by omega)
    (by simp; exact ⟨ha', hd'⟩) (by
      simp only [mem_insert, mem_singleton]
      rintro _ (rfl | rfl) _ (rfl | rfl) hne
      · exact (hne rfl).elim
      · exact ⟨_, ab, bd, hb'⟩
      · exact ⟨_, de, ea, he'⟩
      · exact (hne rfl).elim)
  rw [h2] at hcard
  omega

theorem good_edges (hr : r ≤ n / 2 + 2) (hn : 10000 ≤ n)
    {A B : Finset (Fin n)} (hs : 45 * n ≤ 100 * #B)
    (ha : ∀ a ∈ A, #(holes G B a) ≤ n / 50) : arcs G A A ≤ 2 := by
  rw [arcs_eq]
  by_cases h : ∃ a ∈ A, ∃ b ∈ A, G.Adj a b
  · obtain ⟨a, ha', b, hb', ab⟩ := h
    refine (card_le_card (t := {(a, b), (b, a)}) ?_).trans card_le_two
    rintro ⟨d, e⟩ hde
    obtain ⟨hd, de⟩ := mem_filter.mp hde
    obtain ⟨hd, he⟩ := mem_product.mp hd
    change G.Adj d e at de
    have h₁ := two_rows P hr hn hs ab de
    have h₂ := two_rows P hr hn hs ab.symm de
    have h₃ := two_rows P hr hn hs ab de.symm
    have h₄ := two_rows P hr hn hs ab.symm de.symm
    have := ab.ne
    have := de.ne
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    grind
  · have he : ((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) = ∅ := by
      ext ⟨a, b⟩
      simp
      grind
    simp [he]

end Erdos809Five
