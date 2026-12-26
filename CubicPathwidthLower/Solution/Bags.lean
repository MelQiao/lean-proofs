module

public import Solution.Count

@[expose] public section

open Finset
namespace CubicPathwidthLower

private def Majority (P : Fin 3 → Prop) : Prop :=
  ∀ i j, ¬ P i → ¬ P j → i = j

private theorem Majority.mono {P Q : Fin 3 → Prop} (h : Majority P)
    (h' : ∀ i, P i → Q i) : Majority Q :=
  fun i j hi hj ↦ h i j (mt (h' i) hi) (mt (h' j) hj)

private theorem minority {P : Fin 3 → Prop} (h : ¬ Majority P) : Majority (fun i ↦ ¬ P i) := by
  classical
  have hp : 1 < #{i | ¬ P i} := by
    by_contra! hn
    exact h fun i j hi hj ↦ card_le_one.mp hn i (mem_filter.mpr ⟨mem_univ _, hi⟩)
      j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  have he := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ, Fintype.card_fin] at he
  intro i j hi hj
  exact card_le_one.mp (show #(univ.filter P) ≤ 1 by omega)
    i (mem_filter.mpr ⟨mem_univ _, not_not.mp hi⟩)
    j (mem_filter.mpr ⟨mem_univ _, not_not.mp hj⟩)

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}

/-- Stop at the first bag where at least k left vertices have two incident
edges already seen. Break ties at this bag independently at each left vertex. -/
private theorem threshold (p : Triple V) (time : Fin 3 → V → Fin m)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ Fintype.card V) :
    ∃ (j : Fin m) (A : Finset V) (early : Fin 3 → V → Prop),
      #A = k ∧ (∀ i y, early i y → time i y ≤ j) ∧
      (∀ i y, ¬ early i y → j ≤ time i y) ∧
      ∀ x, Majority (fun i ↦ early i (p i x) ↔ x ∈ A) := by
  classical
  have hv : 0 < Fintype.card V := hk.trans_le hk'
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hv
  let T (i : Fin 3) (x : V) := (time i (p i x)).val
  let S (b : ℕ) : Finset V := univ.filter fun x ↦ Majority (fun i ↦ T i x ≤ b)
  have hm : 0 < m := Nat.zero_lt_of_lt (time 0 v).isLt
  have hlast : k ≤ #(S (m - 1)) := by
    have hs : S (m - 1) = univ := by
      apply filter_true_of_mem
      intro x _ i _ hi
      exact (hi (Nat.le_sub_one_of_lt (time i (p i x)).isLt)).elim
    rwa [hs, card_univ]
  have hex : ∃ b, k ≤ #(S b) := ⟨_, hlast⟩
  let b := Nat.find hex
  have hb : b ≤ m - 1 := Nat.find_min' hex hlast
  let D : Finset V := univ.filter fun x ↦ Majority (fun i ↦ T i x < b)
  have hd : D ⊆ S b := fun x hx ↦ mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hx).2.mono fun _ h ↦ h.le⟩
  have hdk : #D ≤ k := by
    by_cases hb' : b = 0
    · have h0 : D = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have h := (mem_filter.mp hx).2
        rw [hb'] at h
        exact absurd (h 0 1 (Nat.not_lt_zero _) (Nat.not_lt_zero _)) (by decide)
      simp [h0]
    · have hs : D ⊆ S (b - 1) := fun x hx ↦ mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp hx).2.mono fun _ h ↦ Nat.le_sub_one_of_lt h⟩
      by_contra! hn
      have hmin : b ≤ b - 1 := Nat.find_min' hex (hn.le.trans (card_le_card hs))
      omega
  obtain ⟨A, hD, hS, ha⟩ := exists_subsuperset_card_eq hd hdk (Nat.find_spec hex)
  let E (i : Fin 3) (y : V) := (time i y).val < b ∨
    ((time i y).val = b ∧ (p i).symm y ∈ A)
  refine ⟨⟨b, by omega⟩, A, E, ha, ?_, ?_, ?_⟩
  · rintro i y (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  · intro i y h
    exact le_of_not_gt fun h' ↦ h (.inl h')
  · intro x
    by_cases hx : x ∈ A
    · apply (mem_filter.mp (hS hx)).2.mono
      intro i hi
      refine iff_of_true ?_ hx
      rcases hi.lt_or_eq with h | h
      · exact .inl h
      · exact .inr ⟨h, by simpa using hx⟩
    · have h : ¬ Majority (fun i ↦ T i x < b) :=
        fun hh ↦ hx (hD (mem_filter.mpr ⟨mem_univ _, hh⟩))
      apply (minority h).mono
      intro i hi
      refine iff_of_false ?_ hx
      rintro (h' | ⟨_, h'⟩)
      · exact hi h'
      · exact hx (by simpa using h')

variable {W : Type}

/-- A vertex incident to a minority edge occurs on both sides of the
threshold, so consecutiveness puts it in the threshold bag itself. -/
private theorem spans {X : Fin m → Finset W} {v : W} {j : Fin m}
    (interval : ∀ a b c, a ≤ b → b ≤ c → v ∈ X a → v ∈ X c → v ∈ X b)
    (t : Fin 3 → Fin m) (ht : ∀ i, v ∈ X (t i)) (E : Fin 3 → Prop)
    (h₁ : ∀ i, E i → t i ≤ j) (h₂ : ∀ i, ¬ E i → j ≤ t i)
    {Q : Prop} (h : Majority (fun i ↦ E i ↔ Q)) (i : Fin 3) (hi : ¬ (E i ↔ Q)) :
    v ∈ X j := by
  have he : ∃ a, E a ↔ Q := by
    by_contra hn
    have hn' (a) : ¬ (E a ↔ Q) := fun ha ↦ hn ⟨a, ha⟩
    exact absurd (h 0 1 (hn' 0) (hn' 1)) (by decide)
  obtain ⟨a, ha⟩ := he
  by_cases hq : Q
  · exact interval _ _ _ (h₁ a (ha.mpr hq)) (h₂ i (fun h' ↦ hi (iff_of_true h' hq)))
      (ht a) (ht i)
  · exact interval _ _ _ (h₁ i (by by_contra h'; exact hi (iff_of_false h' hq)))
      (h₂ a (mt ha.mp hq)) (ht i) (ht a)

/-- A path decomposition induces a cut with k left vertices on one side. Charge each
crossing edge to the endpoint at which it is a minority edge. This assignment
is injective, even for a triple with repeated edges. -/
theorem cut_of_bags (p : Triple V) (L R : V → W)
    (hl : Function.Injective L) (hr : Function.Injective R) (hdis : ∀ x y, L x ≠ R y)
    (X : Fin m → Finset W)
    (edge : ∀ i y, ∃ j, L ((p i).symm y) ∈ X j ∧ R y ∈ X j)
    (interval : ∀ v a b c, a ≤ b → b ≤ c → v ∈ X a → v ∈ X c → v ∈ X b)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ Fintype.card V) :
    ∃ (A B : Finset V) (j : Fin m), #A = k ∧ #(crossing p A B) ≤ #(X j) := by
  classical
  choose time htime using edge
  obtain ⟨j, A, E, hA, h₁, h₂, hm⟩ := threshold p time hk hk'
  let B : Finset V := univ.filter fun y ↦ Majority (fun i ↦ E i y)
  have hm' (y : V) : Majority (fun i ↦ E i y ↔ y ∈ B) := by
    by_cases hy : y ∈ B
    · exact (mem_filter.mp hy).2.mono fun _ h ↦ iff_of_true h hy
    · have h : ¬ Majority (fun i ↦ E i y) :=
        fun h ↦ hy (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact (minority h).mono fun _ he ↦ iff_of_false he hy
  let left (i : Fin 3) (y : V) := ¬ (E i y ↔ (p i).symm y ∈ A)
  let f (e : Fin 3 × V) := if left e.1 e.2 then L ((p e.1).symm e.2) else R e.2
  have right (i : Fin 3) (y : V) (hc : (i, y) ∈ crossing p A B) (h : ¬ left i y) :
      ¬ (E i y ↔ y ∈ B) :=
    fun he ↦ (mem_filter.mp hc).2 ((not_not.mp h).symm.trans he)
  refine ⟨A, B, j, hA, card_le_card_of_injOn f ?_ ?_⟩
  · rintro ⟨i, y⟩ hc
    change f (i, y) ∈ X j
    by_cases h : left i y
    · rw [show f (i, y) = L ((p i).symm y) from ite_eq_left h]
      let x := (p i).symm y
      have ht (a : Fin 3) : L x ∈ X (time a (p a x)) := by
        simpa using (htime a (p a x)).1
      apply spans (interval _) (fun a ↦ time a (p a x)) ht (fun a ↦ E a (p a x))
        (fun a ↦ h₁ a _) (fun a ↦ h₂ a _) (hm x) i
      simpa [x] using h
    · rw [show f (i, y) = R y from ite_eq_right h]
      exact spans (interval _) (fun a ↦ time a y) (fun a ↦ (htime a y).2)
        (fun a ↦ E a y) (fun a ↦ h₁ a _) (fun a ↦ h₂ a _) (hm' y) i (right i y hc h)
  · rintro ⟨i, y⟩ hc ⟨a, b⟩ hc' he
    dsimp [f] at he
    split_ifs at he with h h' h''
    · have hx := hl he
      have hi : i = a := by
        apply hm ((p i).symm y)
        · simpa using h
        · rw [hx]
          simpa using h'
      subst a
      exact Prod.ext rfl ((p i).symm.injective hx)
    · exact (hdis _ _ he).elim
    · exact (hdis _ _ he.symm).elim
    · have hy := hr he
      subst b
      exact Prod.ext (hm' y i a (right _ _ hc h) (right _ _ hc' h'')) rfl

end CubicPathwidthLower
