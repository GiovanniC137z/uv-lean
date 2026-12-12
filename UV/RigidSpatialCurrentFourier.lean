import UV.RigidSpatialCurrentKernel

/-! Joint integrability, unit mass, and the unscaled forward Fourier
transform of the literal positive Poisson density in three dimensions. -/
noncomputable section
namespace UV.RigidFinish
open UV.SectorPlane MeasureTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace

private theorem pos_time {a:ℝ} (ha:0<a) : ∀ᵐ t ∂oqedHeatMeasure a 0, 0<t := by
  simpa [ae_iff,not_lt] using oqedHeatMeasure_nonnegative_support ha 0

private theorem pos_heat (t:ℝ) (x:Spatial) :
    0≤twoBandDisplacementDensity (sqrt t) x := by
  unfold twoBandDisplacementDensity;positivity

private theorem joint {a:ℝ} (ha:0<a) :
    Integrable (fun p:ℝ×Spatial=>twoBandDisplacementDensity (sqrt p.1) p.2)
      ((oqedHeatMeasure a 0).prod volume) := by
  have hm : Measurable (fun p:ℝ×Spatial=>twoBandDisplacementDensity (sqrt p.1) p.2) := by
    unfold twoBandDisplacementDensity;fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [pos_time ha] with t ht
    simpa only [pow_zero,Complex.ofReal_one,one_mul,Complex.norm_real,Real.norm_of_nonneg (pos_heat _ _)]
      using twoBand_displacement_density_moment 1 (sqrt_pos.mpr ht) 0
  · apply (integrable_const (μ:=oqedHeatMeasure a 0) (1:ℝ)).congr
    filter_upwards [pos_time ha] with t ht
    simp only [Real.norm_of_nonneg (pos_heat _ _)]
    exact (twoBand_displacement_density_mass (sqrt_pos.mpr ht)).symm

theorem poisson_probability {a:ℝ} (ha:0<a) :
    (∀ x,0<poissonDensity a x) ∧ Integrable (poissonDensity a) ∧
      (∫ x,poissonDensity a x) = 1 := by
  haveI := oqedHeatMeasure_probability ha.le (by norm_num : (0:ℝ)≤0)
  refine ⟨fun x=>by unfold poissonDensity; positivity,?_,?_⟩
  · simpa only [poisson_mixture ha] using (joint ha).integral_prod_right
  simp_rw [←poisson_mixture ha]
  rw [←integral_integral_swap (joint ha)]
  calc
    _ = ∫ _ : ℝ, (1:ℝ) ∂oqedHeatMeasure a 0 := by
      apply integral_congr_ae
      filter_upwards [pos_time ha] with t ht
      exact twoBand_displacement_density_mass (sqrt_pos.mpr ht)
    _ = 1 := by simp

theorem poisson_forward {a:ℝ} (ha:0<a) (k:Spatial) :
    (∫ x:Spatial, Complex.exp (-(⟪x,k⟫:ℂ)*Complex.I)*(poissonDensity a x:ℂ)) =
      (exp (-a*‖k‖):ℂ) := by
  let F (t:ℝ) (x:Spatial) := twoBandDisplacementWave (-k) x *
    (twoBandDisplacementDensity (sqrt t) x:ℂ)
  have j : Integrable (Function.uncurry F) ((oqedHeatMeasure a 0).prod volume) := by
    apply (joint ha).mono'
    · unfold Function.uncurry F twoBandDisplacementWave twoBandDisplacementDensity
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · apply ae_of_all
      intro p
      simp only [Function.uncurry,F,norm_mul,twoBand_displacement_wave_norm,one_mul,
        Complex.norm_real,Real.norm_of_nonneg (pos_heat _ _),le_refl]
  calc
    _ = ∫ x:Spatial, ∫ t,F t x ∂oqedHeatMeasure a 0 := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      dsimp only [F]
      rw [integral_const_mul, integral_complex_ofReal, poisson_mixture ha]
      simp only [twoBandDisplacementWave,inner_neg_right,Complex.ofReal_neg]
    _ = ∫ t, ∫ x:Spatial,F t x ∂volume ∂oqedHeatMeasure a 0 :=
      (integral_integral_swap (f:=F) j).symm
    _ = ∫ t, (exp (-t*‖k‖^2):ℂ) ∂oqedHeatMeasure a 0 := by
      apply integral_congr_ae
      filter_upwards [pos_time ha] with t ht
      simpa only [F,twoBandSpatialHop,Complex.ofReal_one,one_mul,sq_sqrt ht.le,norm_neg,neg_mul]
        using twoBand_displacement_fourier 1 (sqrt_pos.mpr ht) (-k)
    _ = _ := by
      rw [integral_complex_ofReal]
      apply congrArg Complex.ofReal
      change laplace (oqedHeatMeasure a 0) (‖k‖^2) = _
      rw [oqedHeatMeasure_laplace ha.le (sq_nonneg _) 0]
      simp [kernel,depthProfile,sqrt_sq (norm_nonneg k)]

end UV.RigidFinish
