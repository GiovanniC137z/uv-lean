import UV.InvariantMassSpectator

/-! The scalar inverse square root as a Stieltjes integral on the positive axis, including its absolute integral at the mass gap. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Real
theorem inverse_scalar {a : ℝ} (ha : 0<a) :
    let f := fun t : ℝ => (√t)⁻¹ * (a+t)⁻¹
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), f t)=π/√a := by
  intro f
  let s := √a
  have hs : 0<s := sqrt_pos.mpr ha
  let F := fun t : ℝ => 2*arctan (√t/s)/s
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    exact ((continuous_const.mul (continuous_arctan.comp (continuous_sqrt.div_const s))).div_const s).continuousAt
  have hd (t : ℝ) (ht : t∈Ioi 0) : HasDerivAt F (f t) t := by
    have ht' : 0<t := ht
    have h := ((((hasDerivAt_sqrt ht'.ne').div_const s).arctan).const_mul 2).div_const s
    convert h using 1
    dsimp only [f]
    have hsa : s^2=a := sq_sqrt ha.le
    have hst : (√t)^2=t := sq_sqrt ht'.le
    have hv := sqrt_pos.mpr ht'
    generalize he : √t = v at hv hst ⊢
    rw [←hsa,←hst]
    have hd' : s^2+v^2≠0 := by positivity
    field_simp [hs.ne',hv.ne',hd']
    ring
  have htop : Tendsto sqrt atTop atTop := by
    rw [show sqrt = (fun x : ℝ => x^(1/2:ℝ)) from funext sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num)
  have ht : Tendsto F atTop (𝓝 (π/s)) := by
    have h := (((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (htop.atTop_div_const hs)).const_mul 2).div_const s
    convert h using 1
    ring
  have hn (t : ℝ) (ht : t∈Ioi 0) : 0≤f t :=
    mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (inv_nonneg.mpr (add_pos ha ht).le)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn ht,?_⟩
  simpa [F,s] using integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn ht

theorem ratio_scalar {s q : ℝ} (hs : 0≤s) (hq : 0≤q) :
    (∫ t in Ioi (0:ℝ), (√t)⁻¹ * (s / (1+(q+t)*s))) = π*√(s/(1+q*s)) := by
  rcases hs.eq_or_lt with h|h
  · simp [←h]
  have he (x : ℝ) : s / (1+x*s) = (s⁻¹+x)⁻¹ := by
    rw [show s⁻¹+x = (1+x*s)/s by field_simp,inv_div]
  simp_rw [he,←add_assoc]
  rw [(inverse_scalar (add_pos_of_pos_of_nonneg (inv_pos.mpr h) hq)).2,
    sqrt_inv,div_eq_mul_inv]

end UV.MassShell