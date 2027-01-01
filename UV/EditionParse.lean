import UV.ContinueThinCurrentSmearing

/-! Free Maxwell covariance of two translated copies of a polygonal current.
The common preparation is any probability law on the readout plane.
No independence of the individual polygon edges is assumed. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped Real ComplexConjugate

namespace UV.EditionParse

private theorem thinPlaneWave_norm (p x : ThinCurrentPlane) : ‖thinPlaneWave p x‖ = 1 := by
  simp [thinPlaneWave, Complex.norm_exp, Complex.mul_re]

private theorem thinPlaneWave_sub (p x y : ThinCurrentPlane) :
    thinPlaneWave p (x - y) = thinPlaneWave p x * conj (thinPlaneWave p y) := by
  unfold thinPlaneWave
  rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

private theorem thinSegment_set_integral (e : ThinCurrentSegment) (p : ThinCurrentPlane) :
    thinCurrentSegmentWave e p = ∫ s in Ioo 0 e.length, thinPlaneWave p (e.point s) := by
  unfold thinCurrentSegmentWave
  rw [intervalIntegral.integral_of_le e.length_nonneg, integral_Ioc_eq_integral_Ioo]

private theorem thinSegmentWave_measurable (e : ThinCurrentSegment) :
    Measurable (thinCurrentSegmentWave e) := by
  have h : Continuous (fun ps : ThinCurrentPlane × ℝ => thinPlaneWave ps.1 (e.point ps.2)) := by
    unfold thinPlaneWave ThinCurrentSegment.point
    fun_prop
  change Measurable (fun p => thinCurrentSegmentWave e p)
  simp_rw [thinSegment_set_integral]
  exact (h.measurable.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioo 0 e.length))).measurable

theorem local_maxwell_integrable (R : ℝ) :
    IntegrableOn (fun p : ThinCurrentPlane => (‖p‖^2)⁻¹) (closedBall 0 R) := by
  rw [←integrable_indicator_iff isClosed_closedBall.measurableSet]
  let f := (Iic R).indicator (fun r : ℝ => (r^2)⁻¹)
  have he : (closedBall (0:ThinCurrentPlane) R).indicator (fun p => (‖p‖^2)⁻¹) = fun p => f ‖p‖ := by
    funext p
    by_cases hp : ‖p‖ ≤ R <;> simp [f,hp]
  rw [he]
  apply (integrable_fun_norm_addHaar (E := ThinCurrentPlane) volume).mpr
  rw [finrank_euclideanSpace,Fintype.card_fin]
  have hh : (fun r : ℝ => r^(4-1) • f r) =ᵐ[volume.restrict (Ioi (0:ℝ))] (Iic R).indicator id := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : r ≠ 0 := (show 0 < r from hr).ne'
    by_cases hb : r ≤ R
    · simp [f,hb,show (4-1:ℕ)=3 by decide,smul_eq_mul]; field_simp
    · simp [f,hb]
  apply (integrable_congr hh).mpr
  rw [integrable_indicator_iff measurableSet_Iic,IntegrableOn,restrict_restrict measurableSet_Iic]
  exact (continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := R)).mono_set (fun r hr => ⟨hr.2.le,hr.1⟩)

variable {ι : Type*} [Fintype ι] (edges : ι → ThinCurrentSegment)

def density (p : ThinCurrentPlane) : ℝ :=
  (2 * π)⁻¹ ^ 4 * thinCurrentNormSq edges p * (‖p‖ ^ 2)⁻¹

theorem density_measurable : Measurable (density edges) := by
  have h (e : ThinCurrentSegment) := thinSegmentWave_measurable e
  unfold density thinCurrentNormSq thinCurrent
  fun_prop

theorem density_integrable (R : ℝ) : IntegrableOn (density edges) (closedBall 0 R) := by
  have hi := (local_maxwell_integrable R).const_mul ((2 * π)⁻¹ ^ 4 * thinPathLength edges ^ 2)
  apply hi.mono' (density_measurable edges).aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  unfold density
  rw [Real.norm_of_nonneg (by have := thinCurrentNormSq_nonneg edges p; positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (thinCurrentNormSq_le_length_sq edges p) (by positivity)) (by positivity)

/-- Free transverse Maxwell covariance evaluated on translates of the same
closed contour, in its complex Fourier representation. -/
def covariance (R : ℝ) (x : ThinCurrentPlane) : ℂ :=
  ∫ p in closedBall 0 R, (density edges p : ℂ) * thinPlaneWave p x

def characteristic (μ : Measure ThinCurrentPlane) (p : ThinCurrentPlane) : ℂ :=
  ∫ x, thinPlaneWave p x ∂μ

theorem averaged_maxwell (R : ℝ) (μ : Measure ThinCurrentPlane) [IsProbabilityMeasure μ] :
    (∫ x, ∫ y, covariance edges R (x-y) ∂μ ∂μ) =
    ((∫ p in closedBall 0 R, density edges p * ‖characteristic μ p‖ ^ 2 : ℝ) : ℂ) := by
  let ν := (volume : Measure ThinCurrentPlane).restrict (closedBall 0 R)
  let F := fun z : (ThinCurrentPlane × ThinCurrentPlane) × ThinCurrentPlane =>
    (density edges z.2 : ℂ) * thinPlaneWave z.2 (z.1.1 - z.1.2)
  have hi : Integrable F ((μ.prod μ).prod ν) := by
    have h : Integrable (density edges) ν := density_integrable edges R
    refine (h.norm.comp_snd (μ.prod μ)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold F thinPlaneWave
      have hm := density_measurable edges
      fun_prop
    · apply Eventually.of_forall
      intro z
      simp [F,thinPlaneWave_norm]
  change (∫ x, ∫ y, ∫ p, F ((x,y),p) ∂ν ∂μ ∂μ) = _
  rw [← integral_prod _ hi.integral_prod_left, ← integral_prod F hi, integral_prod_symm F hi,
      ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with p
  simp only [F, thinPlaneWave_sub, integral_const_mul]
  rw [integral_prod_mul (thinPlaneWave p) (fun y => conj (thinPlaneWave p y)), integral_conj,
    Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  rfl

end UV.EditionParse
