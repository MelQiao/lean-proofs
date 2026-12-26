module

public import Solution.Stability
public import Solution.Sparse

/-!
At most two internal edges leave room for at most one missing cross-edge.
Orient the chosen internal edge a-b so b sees the whole opposite side. A third
vertex d sees it too. Row d uses a different colour at every vertex of this side,
and one fixed cycle supplies three more colours outside that row.
-/

@[expose] public section

namespace Erdos809Five

open Finset SimpleGraph Filter

variable {n r : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {A B : Finset (Fin n)}

omit [DecidableRel G.Adj] in
private lemma full_row (P : Paint G r) {a b d y : Fin n}
    (ab : G.Adj a b) (ad : a ≠ d) (bd : b ≠ d)
    (hn : 2 ≤ #B) (hy : y ∈ B)
    (ha : ∀ x ∈ B, x ≠ y → G.Adj a x)
    (hb : ∀ x ∈ B, G.Adj b x) (hd : ∀ x ∈ B, G.Adj d x)
    (hay : a ≠ y) : #B + 3 ≤ r := by
  obtain ⟨x, hx, hxy⟩ := exists_mem_ne hn y
  have ax := ha x hx hxy
  have row := P.row ab ad bd ax (hd x hx) (hd y hy) (hb y hy) (hb x hx).ne hay hxy
  have rev := P.row ab.symm bd ad (hb y hy) (hd y hy) (hd x hx) ax hay
    (hb x hx).ne hxy.symm
  have hinj : Set.InjOn (P.col d) B := by
    intro i hi j hj he
    by_contra hij
    by_cases hiy : i = y
    · subst i
      exact (P.row ab ad bd (ha j hj (Ne.symm hij)) (hd j hj) (hd y hy)
        (hb y hy) (hb j hj).ne hay (Ne.symm hij)).1 he.symm
    have aj : a ≠ j := by
      by_cases hjy : j = y
      · exact hjy.symm ▸ hay
      exact (ha j hj hjy).ne
    exact (P.row ab ad bd (ha i hi hiy) (hd i hi) (hd j hj)
      (hb j hj) (hb i hi).ne aj hij).1 he
  let C := B.image (P.col d)
  have hax : P.col a x ∉ C := by
    intro h
    obtain ⟨z, hz, he⟩ := mem_image.mp h
    by_cases hxz : x = z
    · subst z
      exact row.2.1 he.symm
    have az : a ≠ z := by
      by_cases hzy : z = y
      · exact hzy.symm ▸ hay
      exact (ha z hz hzy).ne
    exact (P.row ab ad bd ax (hd x hx) (hd z hz) (hb z hz) (hb x hx).ne az hxz).2.2.1 he.symm
  have hby : P.col b y ∉ C := by
    intro h
    obtain ⟨z, hz, he⟩ := mem_image.mp h
    by_cases hzy : z = y
    · subst z
      exact rev.2.1 he.symm
    exact (P.row ab.symm bd ad (hb y hy) (hd y hy) (hd z hz) (ha z hz hzy) hay
      (hb z hz).ne (Ne.symm hzy)).2.2.1 he.symm
  have hab : P.col a b ∉ C := by
    intro h
    obtain ⟨z, hz, he⟩ := mem_image.mp h
    by_cases hzy : z = y
    · subst z
      rw [P.symm a b] at he
      exact rev.2.2.2.1 he.symm
    exact (P.row ab ad bd (ha z hz hzy) (hd z hz) (hd y hy)
      (hb y hy) (hb z hz).ne hay hzy).2.2.2.1 he.symm
  have h₁ := row.2.2.2.2.1
  have h₂ := rev.2.2.2.2.1
  rw [P.symm b a] at h₂
  have h₃ := row.2.2.2.2.2
  have hC := card_le_univ (insert (P.col a b) (insert (P.col a x) (insert (P.col b y) C)))
  rw [card_insert_of_notMem (by simp [h₁, h₂, hab]),
    card_insert_of_notMem (by simp [h₃, hax]), card_insert_of_notMem hby,
    Fintype.card_fin] at hC
  rw [show #C = #B from card_image_of_injOn hinj] at hC
  exact hC

private lemma minus_one (P : Paint G r) (hd : Disjoint A B) (hA : 4 ≤ #A) (hB : 2 ≤ #B)
    (hm : #A * #B ≤ arcs G A B + 1) (hi : 0 < arcs G A A) : #B + 3 ≤ r := by
  let D := (A ×ˢ B).filter fun p ↦ ¬ G.Adj p.1 p.2
  have hD : #D ≤ 1 := by
    have := card_filter_add_card_filter_not (s := A ×ˢ B) (fun p ↦ G.Adj p.1 p.2)
    rw [arcs_eq] at hm
    rw [card_product] at this
    unfold D
    omega
  obtain ⟨i, y, hy, hbad⟩ : ∃ i : Fin n, ∃ y ∈ B, ∀ a ∈ A, ∀ x ∈ B,
      ¬G.Adj a x → a = i ∧ x = y := by
    by_cases h : D.Nonempty
    · obtain ⟨⟨i, y⟩, hiy⟩ := h
      refine ⟨i, y, (mem_product.mp (mem_filter.mp hiy).1).2, ?_⟩
      intro a ha x hx hax
      exact Prod.mk.inj (card_le_one.mp hD (a, x) (mem_filter.mpr
        ⟨mem_product.mpr ⟨ha, hx⟩, hax⟩) _ hiy)
    · obtain ⟨i, _⟩ := card_pos.mp (show 0 < #A by omega)
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < #B by omega)
      exact ⟨i, y, hy, fun a ha x hx hax ↦ (h ⟨(a, x), mem_filter.mpr
        ⟨mem_product.mpr ⟨ha, hx⟩, hax⟩⟩).elim⟩
  obtain ⟨a, ha, b, hb, ab, hbi⟩ : ∃ a ∈ A, ∃ b ∈ A, G.Adj a b ∧ b ≠ i := by
    rw [arcs_eq] at hi
    obtain ⟨⟨a, b⟩, h⟩ := card_pos.mp hi
    obtain ⟨hp, ab⟩ := mem_filter.mp h
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    change G.Adj a b at ab
    by_cases h : b = i
    · subst i
      exact ⟨b, hb, a, ha, ab.symm, ab.ne⟩
    exact ⟨a, ha, b, hb, ab, h⟩
  have h' : #({a, b, i} : Finset (Fin n)) < #A := by
    have := card_insert_le a ({b, i} : Finset (Fin n))
    have := card_le_two (a := b) (b := i)
    omega
  obtain ⟨d, hd', hne⟩ := exists_mem_notMem_of_card_lt_card h'
  simp only [mem_insert, mem_singleton, not_or] at hne
  exact full_row P ab (Ne.symm hne.1) (Ne.symm hne.2.1) hB hy
    (fun x hx hxy ↦ by_contra fun h ↦ hxy (hbad a ha x hx h).2)
    (fun x hx ↦ by_contra fun h ↦ hbi (hbad b hb x hx h).1)
    (fun x hx ↦ by_contra fun h ↦ hne.2.2 (hbad d hd' x hx h).1)
    (fun e ↦ Finset.disjoint_left.mp hd ha (e.symm ▸ hy))

private lemma exact_size {a b : ℕ} (hs : a + b = n) (hp : n ^ 2 / 4 ≤ a * b) :
    n / 2 ≤ a := by
  by_contra! h
  have hb : a + 2 ≤ b := by omega
  have := prod_le (a := a + 1) (b := b - 1) (n := n) (by omega)
  nlinarith [Nat.sub_add_cancel (show 1 ≤ b by omega)]

private lemma finish (P : Paint G r) (hd : Disjoint A B) (hu : A ∪ B = univ)
    (ha : arcs G A A ≤ 2) (hb : arcs G B B ≤ 2) (hab : #A ≤ #B) (hn : 1000000 ≤ n)
    (he : G.edgeSet.ncard = n ^ 2 / 4 + 1) : n / 2 + 3 ≤ r := by
  have hc := part_card hd hu
  have hp := prod_le hc
  have hl := arcs_le G A B
  have ht := arcs_split G hd
  rw [hu, arcs_univ, he] at ht
  have hA : 4 ≤ #A := by
    by_contra! h
    have hs : #A * #B ≤ 4 * n := Nat.mul_le_mul h.le (by omega)
    have h' : n ^ 2 / 4 ≤ 4 * n + 1 := by omega
    have h'' : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 3 := by omega
    nlinarith
  by_cases h : 0 < arcs G A A
  · have := minus_one P hd hA (by omega) (by omega) h
    omega
  have := exact_size hc (by omega)
  have h' := minus_one P hd.symm (by omega) (by omega)
    (by rw [arcs_comm, mul_comm #B]; omega) (by omega)
  omega

theorem lower : ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (G : SimpleGraph (Fin n)),
    G.edgeSet.ncard = n ^ 2 / 4 + 1 → ∀ C : G.EdgeLabeling (Fin r),
    (∀ f : (cycleGraph 5).Copy G, IsRainbow f.toHom C) → n / 2 + 3 ≤ r := by
  classical
  filter_upwards [sparse, eventually_ge_atTop 1000000] with n hs hn
  intro r G he C hc
  by_contra! h
  obtain ⟨P⟩ := hasPaint (by omega) C hc
  obtain ⟨A, B, hd, hu, ha, hb⟩ := stability P (by omega) hn he (hs G r (by omega) P)
  rcases le_total #A #B with h' | h'
  · exact h.not_ge (finish P hd hu ha hb h' hn he)
  exact h.not_ge (finish P hd.symm (by rw [union_comm, hu]) hb ha h' hn he)

end Erdos809Five
