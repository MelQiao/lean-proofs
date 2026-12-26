module

public import Solution.Common
public import Mathlib.Order.Interval.Finset.Fin

/-!
The star colouring of Burr, Erdős, Graham and Sós, Theorem 4.1.
Take a complete bipartite graph with smaller side B and add one edge u-v on the
other side. Each vertex of B centres a monochromatic star after u and v are deleted.
Use three new colours on the edges from u, the edges from v, and u-v itself.
-/

@[expose] public section

namespace Erdos809Five

open Finset SimpleGraph

variable {n r : ℕ} {G : SimpleGraph (Fin n)}

private lemma rainbow_of_paint (P : Paint G r) (f : (cycleGraph 5).Copy G) :
    IsRainbow f.toHom (EdgeLabeling.mk (fun a b _ ↦ P.col a b) (fun a b _ ↦ P.symm b a)) := by
  let C : G.EdgeLabeling (Fin r) :=
    EdgeLabeling.mk (fun a b _ ↦ P.col a b) (fun a b _ ↦ P.symm b a)
  let e (i : Fin 5) : (cycleGraph 5).edgeSet :=
    ⟨s(i, i + 1), (show ∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1) by decide) i⟩
  have surj : Function.Surjective e := by
    rintro ⟨t, ht⟩
    induction t using Sym2.inductionOn with
    | _ a b =>
      have ha : (cycleGraph 5).Adj a b := ht
      rcases (show ∀ a b, (cycleGraph 5).Adj a b → b = a + 1 ∨ a = b + 1 by decide)
        a b ha with h | h
      · exact ⟨a, Subtype.ext (by change s(a, a + 1) = s(a, b); rw [h])⟩
      · exact ⟨b, Subtype.ext (by change s(b, b + 1) = s(a, b); rw [h, Sym2.eq_swap])⟩
  let g := f.toHom
  let c (i : Fin 5) := P.col (g i) (g (i + 1))
  have h (i : Fin 5) : c i ≠ c (i + 1) ∧ c i ≠ c (i + 1 + 1) := by
    have adj (i : Fin 5) : G.Adj (g i) (g (i + 1)) :=
      g.map_adj ((show ∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1) by decide) i)
    have close : G.Adj (g (i + 1 + 1 + 1 + 1)) (g i) :=
      g.map_adj ((show ∀ i : Fin 5, (cycleGraph 5).Adj (i + 1 + 1 + 1 + 1) i by decide) i)
    have ne (j k : Fin 5) (h : j ≠ k) : g j ≠ g k := fun he ↦ h (f.injective he)
    exact P.rainbow (adj i) (adj _) (adj _) (adj _) close
      (ne _ _ ((show ∀ i : Fin 5, i ≠ i + 1 + 1 by decide) i))
      (ne _ _ ((show ∀ i : Fin 5, i ≠ i + 1 + 1 by decide) _))
      (ne _ _ ((show ∀ i : Fin 5, i ≠ i + 1 + 1 by decide) _))
      (ne _ _ ((show ∀ i : Fin 5, i + 1 + 1 + 1 ≠ i by decide) i))
      (ne _ _ ((show ∀ i : Fin 5, i + 1 + 1 + 1 ≠ i by decide) _))
  change Function.Injective (C.pullback f.toHom)
  intro a b he
  obtain ⟨i, rfl⟩ := surj a
  obtain ⟨j, rfl⟩ := surj b
  change c i = c j at he
  rcases (show ∀ i j : Fin 5, i = j ∨ j = i + 1 ∨ j = i + 1 + 1 ∨
    i = j + 1 ∨ i = j + 1 + 1 by decide) i j with h' | h' | h' | h' | h'
  · rw [h']
  · exact ((h i).1 (he.trans (congrArg c h'))).elim
  · exact ((h i).2 (he.trans (congrArg c h'))).elim
  · exact ((h j).1 (he.symm.trans (congrArg c h'))).elim
  · exact ((h j).2 (he.symm.trans (congrArg c h'))).elim

variable {u v : Fin n} {B : Finset (Fin n)}

private def link (B : Finset (Fin n)) (u v x y : Fin n) : Prop :=
  (x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B) ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)

private def star (B : Finset (Fin n)) (u v x y : Fin n) : ℕ :=
  if x ∈ B then
    if y = u then 0 else if y = v then 1 else x.val + 3
  else if y ∈ B then
    if x = u then 0 else if x = v then 1 else y.val + 3
  else 2

private lemma star_rainbow (hu : u ∉ B) (hv : v ∉ B) (huv : u ≠ v)
    {a b c d e : Fin n}
    (ab : link B u v a b) (bc : link B u v b c) (cd : link B u v c d)
    (de : link B u v d e) (ea : link B u v e a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (da : d ≠ a) (eb : e ≠ b) :
    star B u v a b ≠ star B u v b c ∧ star B u v a b ≠ star B u v c d := by
  unfold link at *
  unfold star
  grind

private lemma size (hn : 4 ≤ n) : (n - n / 2) * (n / 2) = n ^ 2 / 4 := by
  have h : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  generalize n / 2 = m at *
  rcases h with h | h
  · rw [show n - m = m by omega, h]
    apply Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith) |>.symm
  · rw [show n - m = m + 1 by omega, h]
    apply Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith) |>.symm

private lemma edge_count [DecidableRel G.Adj] (hu : u ∉ B) (hv : v ∉ B) (huv : u ≠ v)
    (hg : ∀ x y, G.Adj x y ↔ link B u v x y) :
    G.edgeSet.ncard = #Bᶜ * #B + 1 := by
  have h₁ : arcs G Bᶜ Bᶜ = 2 := by
    rw [arcs_eq]
    have h : ((Bᶜ ×ˢ Bᶜ).filter fun p ↦ G.Adj p.1 p.2) = {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_compl, hg, mem_insert, mem_singleton,
        Prod.mk.injEq, link]
      grind
    rw [h, card_pair (by simp [huv])]
  have h₂ : arcs G Bᶜ B = #Bᶜ * #B := by
    rw [arcs_eq, filter_true_of_mem, card_product]
    intro p hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    exact (hg _ _).mpr (.inr (.inl ⟨mem_compl.mp hx, hy⟩))
  have h₃ : arcs G B B = 0 := by
    rw [arcs_eq, filter_false_of_mem, card_empty]
    intro p hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    rw [hg, link]
    grind
  have h := arcs_split G (show Disjoint Bᶜ B from disjoint_compl_left)
  rw [union_comm, union_compl, arcs_univ] at h
  omega

theorem upper (hn : 4 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = n ^ 2 / 4 + 1 ∧
      ∃ c : G.EdgeLabeling (Fin (n / 2 + 3)), ∀ f : (cycleGraph 5).Copy G,
        IsRainbow f.toHom c := by
  classical
  let u : Fin n := ⟨n / 2, by omega⟩
  let v : Fin n := ⟨n / 2 + 1, by omega⟩
  let B := Iio u
  have hB : #B = n / 2 := Fin.card_Iio u
  have hu : u ∉ B := by simp [B]
  have hv : v ∉ B := by simp [B, u, v]
  have huv : u ≠ v := by simp [u, v]
  let G : SimpleGraph (Fin n) := {
    Adj := link B u v
    symm := ⟨by unfold link; grind⟩
    loopless := ⟨by unfold link; grind⟩ }
  have hs (x y : Fin n) (h : G.Adj x y) : star B u v y x = star B u v x y := by
    change link B u v x y at h
    unfold link at h
    unfold star
    grind
  have ht (x y : Fin n) : star B u v x y < n / 2 + 3 := by
    have hx : x ∈ B → x.val < n / 2 := fun h ↦ (show x < u from mem_Iio.mp h)
    have hy : y ∈ B → y.val < n / 2 := fun h ↦ (show y < u from mem_Iio.mp h)
    unfold star
    split_ifs <;> grind
  let c (x y : Fin n) : Fin (n / 2 + 3) :=
    ⟨if G.Adj x y then star B u v x y else 0, by split; exact ht x y; omega⟩
  have cs (x y : Fin n) : c x y = c y x := by
    apply Fin.ext
    by_cases h : G.Adj x y
    · simp [c, h, h.symm, hs x y h]
    simp [c, h, mt Adj.symm h]
  let P : Paint G (n / 2 + 3) := ⟨c, cs, by
    intro a b d e f ab bd de ef fa ad be df ea fb
    have h := star_rainbow hu hv huv ab bd de ef fa ad be df ea fb
    simpa [c, ab, bd, de] using h⟩
  refine ⟨G, ?_, _, rainbow_of_paint P⟩
  rw [edge_count hu hv huv (fun _ _ ↦ Iff.rfl), card_compl, hB, Fintype.card_fin, size hn]

end Erdos809Five
