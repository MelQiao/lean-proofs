module

public import Directions

/-!
# Empty annuli force concentration

This is a qualitative SO(3) version of Machado, arXiv:2401.14062,
Lemma 3.9. We use the chord formula for a commutator. Each fibre of a
finite cover of the commutators yields one translate of a tube.
-/

@[expose] public section

open MeasureTheory Pointwise Set Topology Green78Compact Rotation Green78Caps Real

namespace Green78Cover

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact

def Diffuse (N : ℕ) (V X : Set SO3) : Prop :=
  ∀ g : SO3, ¬Covered N X ((axis g : Set SO3)*V)

variable {L V X : Set SO3} {K : ℕ} {e : ℝ}

lemma small_ball (ho : IsOpen V) (h1 : 1 ∈ V) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ a : SO3, chord a < r → a ∈ V := by
  obtain ⟨r,hr,hr',h⟩ := uniform_positive ho.isClosed_compl.isCompact chord_cont fun a ha =>
    lt_of_le_of_ne (chord_nonneg a) fun h => ha ((chord_zero a).mp h.symm ▸ h1)
  exact ⟨r,hr,hr',fun a ha => by_contra fun hn => ha.not_ge (h a hn)⟩

lemma comm_distance (g x y : SO3) (t : ℝ) :
    let a := rot g t
    let f := fun w : SO3 => a⁻¹*(w*a*w⁻¹)
    chord ((f x)⁻¹*f y)^2 =
      (1-z (g⁻¹*(x⁻¹*y)*g))*sin t^2 * (2 - (1-z (g⁻¹*(x⁻¹*y)*g))*sin t^2) := by
  dsimp only
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,rot_conj,rot_conj,chord_parallel]
  simp only [mul_inv_rev,mul_assoc]

lemma comm_short (g x : SO3) (t : ℝ) (hx : 31/32 ≤ z (g⁻¹*x*g)) :
    chord ((rot g t)⁻¹*(x*rot g t*x⁻¹)) ≤ chord (rot g t)/4 := by
  rw [rot_conj,chord_rot]
  apply le_of_sq_le_sq _ (by positivity)
  have he := chord_shift g (x*g) t
  rw [← mul_assoc] at he
  rw [div_pow,sq_abs]
  linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (sin t))]

lemma Diffuse.escape (hn : Diffuse K V X) (hk : 1 ≤ K)
    (hV : ∀ g a : SO3, 1-z (g⁻¹*a*g) < e → a ∈ (axis g : Set SO3)*V)
    (hx : ∀ a ∈ X, ∀ g : SO3, 31/32 ≤ z (g⁻¹*a*g)) :
    ∀ g : SO3, ∃ x ∈ X, z (g⁻¹*x*g) ∈ Icc 0 (1-e) := by
  intro g
  by_contra! h
  refine hn g ((Covered.of_subset ?_).mono hk)
  intro a ha
  apply hV
  by_contra! he
  exact h a ha ⟨by linarith [hx a ha g],by linarith⟩

lemma Diffuse.no_gap (hn : Diffuse (K^7) V X) (hk : 1 ≤ K)
    (hL : IsCompact L) (ha : Approximate L K) (he : 0 < e) (he' : e ≤ 1)
    (hV : ∀ g a : SO3, 1-z (g⁻¹*a*g) < e → a ∈ (axis g : Set SO3)*V)
    (hX : X ⊆ L^2) (hr : ∀ a ∈ X, chord a ≤ 1/2)
    (hx : ∀ a ∈ X, ∀ g : SO3, 31/32 ≤ z (g⁻¹*a*g))
    {q : ℝ} (hq : 0 < q) (hv : ∀ a : SO3, chord a < q → a ∈ V) :
    ∃ a ∈ L^2, q ≤ chord a ∧ chord a ≤ (2/e)*q := by
  have hex : ∃ x ∈ X, q ≤ chord x := by
    by_contra! h
    refine hn 1 ((Covered.of_subset ?_).mono (Nat.one_le_pow 7 K (by omega)))
    exact fun x hx => mem_mul.mpr ⟨1,(axis _).one_mem,x,hv x (h x hx),one_mul _⟩
  obtain ⟨x₀,hx₀,hq₀⟩ := hex
  obtain ⟨a,⟨ha₂,haq⟩,hm⟩ := ((pow_compact hL 2).inter_right
    (isClosed_le continuous_const chord_cont)).exists_isMinOn
      ⟨x₀,hX hx₀,hq₀⟩ chord_cont.continuousOn
  have hsmall : chord a ≤ 1/2 := (hm ⟨hX hx₀,hq₀⟩).trans (hr x₀ hx₀)
  refine ⟨a,ha₂,haq,?_⟩
  by_contra! hbig
  obtain ⟨g,t,ht,rfl⟩ := walk a
  let a := rot g t
  have hp : 0 < chord a := hq.trans_le haq
  let f := fun w : SO3 => a⁻¹*(w*a*w⁻¹)
  have hf (x : SO3) (h : x ∈ X) : f x ∈ L^8 := by
    have hi : (L^2)⁻¹ = L^2 := by rw [← inv_pow,ha.2.1]
    have hh := inv_mem_inv.mpr (hX h)
    have hu := inv_mem_inv.mpr ha₂
    rw [hi] at hh hu
    simpa only [← pow_add] using mul_mem_mul hu (mul_mem_mul (mul_mem_mul (hX h) ha₂) hh)
  obtain ⟨F,hf',hcov⟩ := ha.covers 7
  apply hn g
  refine (fiber_cover f (F := F) (B := L) (fun x h => hcov (hf x h)) ?_).mono hf'
  intro x h y h' hxy
  rw [ha.2.1,← sq] at hxy
  have hdist : chord ((f x)⁻¹*f y) < q := by
    by_contra! hq'
    have hle : chord a ≤ chord ((f x)⁻¹*f y) := hm ⟨hxy,hq'⟩
    have h₁ : chord (f x) ≤ chord a/4 := comm_short _ _ _ (hx x h g)
    have h₂ : chord (f y) ≤ chord a/4 := comm_short _ _ _ (hx y h' g)
    linarith [chord_mul (f x)⁻¹ (f y),chord_inv (f x)]
  apply hV
  by_contra! hb
  have hi : (1-z (g⁻¹*(x⁻¹*y)*g))*chord a^2 ≤ chord ((f x)⁻¹*f y)^2 := by
    have hh := comm_distance g x y t
    change chord ((f x)⁻¹*f y)^2 = _ at hh
    rw [hh,show chord a = sin t from chord_principal g ht]
    apply le_mul_of_one_le_right (mul_nonneg (by linarith) (sq_nonneg _))
    have hle : sin t^2 ≤ 1/2 := by
      rw [← chord_principal g ht]
      nlinarith [chord_nonneg (rot g t)]
    linarith [mul_le_mul (show 1-z (g⁻¹*(x⁻¹*y)*g) ≤ 2 by linarith [(z_mem (g⁻¹*(x⁻¹*y)*g)).1])
      hle (sq_nonneg _) (by norm_num)]
  have hlarge : 2*q < e*chord a := by
    rw [div_mul_eq_mul_div] at hbig
    linarith [(div_lt_iff₀ he).mp hbig]
  have hs := mul_self_lt_mul_self (by positivity) hlarge
  have hh : e^2 ≤ 1-z (g⁻¹*(x⁻¹*y)*g) := by nlinarith
  nlinarith only [hi,hs,mul_le_mul_of_nonneg_right hh (sq_nonneg (chord a)),
    mul_self_lt_mul_self (chord_nonneg _) hdist,sq_nonneg q]

end Green78Cover
