import UV.ReturnMoment

noncomputable section
namespace UV.ClosedReturn
open Set Filter Real MeasureTheory ProbabilityTheory UV.NeutralTipCharge UV.SectorPlane UV.NeutralTipMaxwell
open private midDepth from UV.ClosedReturnFourier
open private density_cap from UV.SwitchedReturnHeat
open private standard_radial_moment variance_measurable from UV.SwitchedReturnShort

/-- Both integrations at fixed depth and dwell. This also covers moment zero.
The radial transition has been folded to the larger endpoint. -/
theorem short_estimate {d κ : ℝ} (hd : 0<d) (hk : 0<κ) (n : ℕ) :
    ∃ A>0, ∀ b∈Ioc (0:ℝ) 1, ∀ τ≥0, Integrable (cost d κ b τ n) (massMarks κ) ∧
    (∫ a,cost d κ b τ n a ∂massMarks κ) ≤
      A*b^(-(3/2):ℝ)*((τ/b^3)^n+(τ/b^2)^n) := by
  let K := ((4*π*κ)^(3/2:ℝ))⁻¹
  have hK : 0<K := by unfold K;positivity
  obtain ⟨C,hC,upper⟩ := switched_return_variance hd
  let f := fun a : ℝ×Spatial => (2*a.1^2+1)^n*‖a.2‖^(2*n)
  have hi : Integrable f (massMarks κ) :=
    (standard_radial_moment n).mul_prod (heat_step_moments hk (2*n))
  let F := ∫ a,f a ∂massMarks κ
  have hF : 0≤F := integral_nonneg fun _ => by unfold f;positivity
  refine ⟨K*C^n*(1+F),by positivity,?_⟩
  intro b hb τ ht
  have bp := hb.1
  let S := (τ/b^3)^n+(τ/b^2)^n
  let B := K*C^n*b^(-(3/2):ℝ)*S
  have hS : 0≤S := by unfold S;positivity
  have hB : 0≤B := by unfold B;positivity
  have pt (a : ℝ×Spatial) : ‖cost d κ b τ n a‖ ≤ B*f a := by
    let u := larger b τ a.1
    let z := sqrt b • a.2
    have up : b≤u := le_add_of_nonneg_right (by positivity)
    have gap : (b-u)^2=2*τ*a.1^2 := by
      unfold u larger
      rw [sub_add_cancel_left,neg_sq,mul_pow,sq_abs,sq_sqrt (by positivity)]
    have len : ‖z‖^2=b*‖a.2‖^2 := by
      unfold z
      rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt bp.le]
    have bound := upper bp hb.2 le_rfl up ht z
    rw [gap,len,show C*(b*‖a.2‖^2)*(2*τ*a.1^2/b^4+τ/b^3)=
        C*‖a.2‖^2*(2*a.1^2*(τ/b^3)+τ/b^2) by field_simp] at bound
    have hpos := (fourier_variance_bounds hd bp (bp.trans_le up) ht z).1
    have dc := density_cap hk bp up (-z)
    have nn : 0≤twoBandDisplacementDensity (sqrt (κ*u)) (-z) := by unfold twoBandDisplacementDensity; positivity
    change ‖returnHalfVariance d b u τ z ^ n * twoBandDisplacementDensity (sqrt (κ*u)) (-z)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hpos n) nn)]
    have H := pow_le_pow_left₀ hpos bound n
    rw [mul_pow] at H
    have p := H.trans (mul_le_mul_of_nonneg_left
      (scale_moment n (v:=a.1) (by positivity : 0≤τ/b^3) (by positivity : 0≤τ/b^2)) (by positivity))
    apply (mul_le_mul p dc nn (by positivity)).trans_eq
    dsimp only [B,f,K,S]
    rw [pow_mul,mul_pow]
    ring
  have major := hi.const_mul B
  have ii := major.mono' (cost_m d κ b τ hd bp ht n).aestronglyMeasurable (ae_of_all _ pt)
  refine ⟨ii,?_⟩
  have h := (le_abs_self _).trans (norm_integral_le_of_norm_le major (ae_of_all _ pt))
  rw [integral_const_mul] at h
  change _ ≤ B*F at h
  apply h.trans
  change _ ≤ _*S
  unfold B
  linarith [hB]

end UV.ClosedReturn
