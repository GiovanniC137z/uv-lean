import UV.NormalRaySymbols

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction RealInnerProductSpace
namespace UV.NormalRay
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


/-- G is the graph of the shifted positive operator. -/
def solution (G : E → E → Prop) (χ : E) (u : ℝ → E) : Prop :=
  ContinuousOn u (Ici 0) ∧ u 0=χ ∧ (∃ C,∀ r≥0, ‖u r‖ ≤ C) ∧
    ∃ v a : ℝ → E, ∀ r>0, HasDerivAt u (v r) r ∧ HasDerivAt v (a r) r ∧ G (u r) (a r)

theorem unique {G : E → E → Prop} (pos : ∀ x y z w, G x y → G z w → 0≤⟪x-z,y-w⟫)
    {χ : E} {u w : ℝ → E} (hu : solution G χ u) (hw : solution G χ w) :
    EqOn u w (Ici 0) := by
  obtain ⟨cu,bu,⟨C,hC⟩,v,a,hv⟩ := hu
  obtain ⟨cw,bw,⟨D,hD⟩,z,b,hz⟩ := hw
  let f := fun r => ‖u r-w r‖^2
  let d := fun r => 2*⟪u r-w r,v r-z r⟫
  have hf (r : ℝ) (hr : 0<r) : HasDerivAt f (d r) r :=
    ((hv r hr).1.sub (hz r hr).1).norm_sq
  have hd (r : ℝ) (hr : 0<r) :
      HasDerivAt (deriv f) (2*(⟪u r-w r,a r-b r⟫+⟪v r-z r,v r-z r⟫)) r := by
    have h : HasDerivAt d _ r := (HasDerivAt.inner ℝ ((hv r hr).1.sub (hz r hr).1)
      ((hv r hr).2.1.sub (hz r hr).2.1)).const_mul 2
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with t ht using (hf t ht).deriv
  have hconv : ConvexOn ℝ (Ici 0) f := by
    apply convexOn_of_deriv2_nonneg (convex_Ici _) ((cu.sub cw).norm.pow 2)
    · rw [interior_Ici]; exact fun r hr => (hf r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro r hr
      change 0≤deriv (deriv f) r
      rw [(hd r hr).deriv]
      exact mul_nonneg (by norm_num) (add_nonneg
        (pos _ _ _ _ (hv r hr).2.2 (hz r hr).2.2) real_inner_self_nonneg)
  have h0 : f 0=0 := by simp [f,bu,bw]
  intro r hr
  rcases (show 0≤r from hr).eq_or_lt with e|hp
  · rw [←e,bu,bw]
  suffices f r=0 by simpa [f,sub_eq_zero] using this
  by_contra H
  have l := lt_of_le_of_ne (show 0≤f r by unfold f;positivity) (Ne.symm H)
  let t := r+(C+D)^2/(f r/r)
  have ht : r<t := lt_add_of_pos_right _ (by
    have P : 0<C+D := lt_of_lt_of_le (norm_sub_pos_iff.mpr
      (show u r≠w r from fun e => H (by simp [f,e]))) ((norm_sub_le _ _).trans (add_le_add (hC r hr) (hD r hr)))
    positivity)
  have h := hconv.secant_mono (left_mem_Ici) hr (hp.trans ht).le hp.ne' (hp.trans ht).ne' ht.le
  rw [h0,sub_zero,sub_zero,sub_zero,sub_zero,le_div_iff₀ (hp.trans ht)] at h
  have hb : f t ≤ (C+D)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hC t (hp.trans ht).le)
      (hD t (hp.trans ht).le))) 2
  have he : f r/r*t=f r+(C+D)^2 := by unfold t;field_simp
  linarith

end UV.NormalRay
