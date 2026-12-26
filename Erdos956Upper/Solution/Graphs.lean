module

public import Solution.Body

/-!
# Translates of the upper graph

Two distinct intersection points give a parallelogram of four points on the
upper boundary. Both inner vertices must coincide with the interpolants on
the diagonal joining the leftmost and rightmost points, since their ordinates
sum to the same value. The flat chord lemma then forces the centre difference
into D − D.
-/

@[expose] public section

namespace Erdos956Upper.Body

open scoped Pointwise

variable (A : Body)

lemma parallelogram {p q r s : Pt} (hp : A.Upper p) (hq : A.Upper q)
    (hr : A.Upper r) (hs : A.Upper s) (h : r + s = p + q)
    (hl : p.1 < r.1) (hu : r.1 < q.1) : r - p ∈ A.D - A.D := by
  have hseg : r.1 ∈ openSegment ℝ p.1 q.1 := by
    rw [openSegment_eq_Ioo (hl.trans hu)]
    exact ⟨hl, hu⟩
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  have h1 : (a • p + b • q).1 = r.1 := heq
  have hsum : (a • p + b • q) + (b • p + a • q) = r + s := by
    rw [h]
    linear_combination (norm := module) hab • (p + q)
  have h2 : (b • p + a • q).1 = s.1 := by
    have hx := congrArg Prod.fst hsum
    rw [Prod.fst_add, Prod.fst_add r s, h1] at hx
    exact add_left_cancel hx
  have h3 := A.upper_le hr (A.convex (A.upper_mem hp) (A.upper_mem hq) ha.le hb.le hab) h1
  have h4 := A.upper_le hs (A.convex (A.upper_mem hp) (A.upper_mem hq) hb.le ha.le
    ((add_comm _ _).trans hab)) h2
  have he : a • p + b • q = r := by
    apply Prod.ext h1
    have hy := congrArg Prod.snd hsum
    rw [Prod.snd_add, Prod.snd_add r s] at hy
    linarith
  rw [← he]
  exact A.flat (A.upper_mem hp) (A.upper_mem hq) ha hb hab (he ▸ A.upper_out hr)

lemma upper_eq {p q : Pt} (hp : A.Upper p) (hq : A.Upper q) (he : p.1 = q.1) : p = q :=
  Prod.ext he (hp.2.trans ((congrArg A.height he).trans hq.2.symm))

lemma unique {c d u w : Pt} (hc : c ≠ d) (hd : d - c ∉ A.D - A.D)
    (hcu : A.Upper (u - c)) (hcw : A.Upper (w - c))
    (hdu : A.Upper (u - d)) (hdw : A.Upper (w - d)) : u = w := by
  wlog hcd : c.1 ≤ d.1 generalizing c d
  · refine this hc.symm ?_ hdu hdw hcu hcw (le_of_not_ge hcd)
    rintro h
    obtain ⟨p, hp, q, hq, he⟩ := Set.mem_sub.mp h
    exact hd (Set.mem_sub.mpr ⟨q, hq, p, hp, by rw [← neg_sub, he, neg_sub]⟩)
  wlog huw : u.1 ≤ w.1 generalizing u w
  · exact (this hcw hcu hdw hdu (le_of_not_ge huw)).symm
  obtain hcd | hcd := hcd.eq_or_lt
  · exact (hc (sub_right_inj.mp (A.upper_eq hcu hdu (by simp [hcd])))).elim
  obtain huw | huw := huw.eq_or_lt
  · exact sub_left_inj.mp (A.upper_eq hcu hcw (by simp [huw]))
  apply False.elim
  apply hd
  convert A.parallelogram hdu hcw hcu hdw (by abel)
    (by simp only [Prod.fst_sub]; linarith) (by simp only [Prod.fst_sub]; linarith) using 1
  abel

noncomputable def graphs (S : Set Pt)
    (hsep : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → d - c ∉ A.D - A.D) : Family where
  onCurve c u := c ∈ S ∧ A.Upper (u - c)
  height c x := c.2 + A.height (x - c.1)
  value := by
    intro c u hu
    exact (sub_eq_iff_eq_add'.mp hu.2.2)
  between := by
    intro c u w hu hw x hx
    have hd : x - c.1 ∈ A.domain := A.domain_interval hu.2.1 hw.2.1
      ⟨sub_le_sub hx.1 (le_refl _), sub_le_sub hx.2 (le_refl _)⟩
    exact ⟨hu.1, hd, add_sub_cancel_left _ _⟩
  cont := by
    intro c u w hu hw
    refine continuousOn_const.add (A.continuous_height.comp
      (continuous_id.sub continuous_const).continuousOn ?_)
    exact fun x hx => A.domain_interval hu.2.1 hw.2.1
      ⟨sub_le_sub hx.1 (le_refl _), sub_le_sub hx.2 (le_refl _)⟩
  unique := fun hc hcu hcw hdu hdw =>
    A.unique hc (hsep _ hcu.1 _ hdu.1 hc) hcu.2 hcw.2 hdu.2 hdw.2

end Erdos956Upper.Body
