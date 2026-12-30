import UV.LightFrontDerivative
import UV.ContinueRigidSphereAxial

/-! Full three-dimensional orientation average with a separate polar
axis at each spatial momentum. -/
noncomputable section
namespace UV.PortLightFront
open Real MeasureTheory Set UV.SectorPlane UV.ContinueRigidLaw
open scoped RealInnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {E : Ω → ℝ} {k : Ω → Spatial}

theorem axis (p : Spatial) : ∃ a : Direction, p=‖p‖ • a.val := by
  by_cases h : p=0
  · exact ⟨⟨EuclideanSpace.single (0:Fin 3) 1,by simp [EuclideanSpace.norm_single]⟩,by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  exact ⟨⟨‖p‖⁻¹ • p,by rw [norm_smul,norm_of_nonneg (by positivity : 0≤‖p‖⁻¹),inv_mul_cancel₀ hp.ne']⟩,
    (smul_inv_smul₀ hp.ne' p).symm⟩

theorem solid (p : Spatial) (b r : ℝ) :
    (∫ n : Direction,sin (b-⟪p,r • n.val⟫) ∂solidAngle) =
    2*π * (∫ u in (-1:ℝ)..1, sin (b-r*‖p‖*u)) := by
  obtain ⟨a,ha⟩ := axis p
  let f := fun u => sin (b-r*‖p‖*u)
  have e : (fun n : Direction => sin (b-⟪p,r • n.val⟫)) = fun n => f (axialProjection a n) := by
    funext n
    have he : ⟪p,r • n.val⟫=r*‖p‖*axialProjection a n := by
      conv_lhs => rw [ha,real_inner_smul_left,real_inner_smul_right]
      unfold axialProjection
      ring
    rw [he]
  have hf : Measurable f := by unfold f;fun_prop
  rw [e,←integral_map (continuous_axialProjection a).measurable.aemeasurable
    hf.aestronglyMeasurable,map_axialProjection_solidAngle,axialSolidAngle,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity),intervalIntegral.integral_of_le (by norm_num)]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]

def spherical (E : Ω → ℝ) (k : Ω → Spatial) (t r : ℝ) :=
  (2 * ∫ n : Direction,(∫ ω,sin (E ω*t-⟪k ω,r • n.val⟫) ∂μ) ∂solidAngle)/(4*π)

variable [IsFiniteMeasure μ]

theorem spherical_eq (hE : Measurable E) (hk : Measurable k) (t r : ℝ) :
    spherical μ E k t r = mean μ E (fun ω => ‖k ω‖) t r := by
  let F := fun n : Direction => fun ω => sin (E ω*t-⟪k ω,r • n.val⟫)
  have hi : Integrable (Function.uncurry F) (solidAngle.prod μ) := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have hv : Measurable (fun w : Direction × Ω => w.1.val) :=
        measurable_subtype_coe.comp measurable_fst
      have hj : Measurable (fun w : Direction × Ω => ⟪k w.2,r • w.1.val⟫) :=
        (continuous_fst.inner continuous_snd).measurable.comp ((hk.comp measurable_snd).prodMk ((measurable_const (a:=r)).smul hv))
      exact (continuous_sin.measurable.comp (((hE.comp measurable_snd).mul_const t).sub hj))
    · filter_upwards with w
      rw [norm_eq_abs]
      exact abs_sin_le_one _
  change (2 * ∫ n,(∫ ω,F n ω ∂μ) ∂solidAngle)/(4*π) = _
  rw [integral_integral_swap hi]
  unfold F mean
  simp_rw [solid]
  rw [integral_const_mul]
  have hp := Real.pi_pos
  field_simp
  norm_num
  simp_rw [mul_comm t]

theorem wave_derivative (hE : Measurable E) (hk : Measurable k) (t r : ℝ) :
    HasDerivAt (fun z => z*spherical μ E k t z)
      (2*∫ ω,sin (E ω*t)*cos (r*‖k ω‖) ∂μ) r := by
  simp_rw [spherical_eq μ hE hk]
  exact radial_derivative μ hE hk.norm t r

end UV.PortLightFront
