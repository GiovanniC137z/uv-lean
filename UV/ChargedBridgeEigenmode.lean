import UV.ChargedBridgeLaw
import UV.ContinueCollarEigenSpectrum

/-! Apply the common-return moment criterion to normalized solutions of
the quartic charged radial eigenvalue equation with Dirichlet tip data. -/

noncomputable section
open Set MeasureTheory Real UV.CollarEigenmode
open scoped ENNReal
namespace UV.ChargedBridge

def midpointLaw (u : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity fun r : ℝ => ENNReal.ofReal (u r ^ 2)

private theorem inv_weight {p : ℝ} (hp : 0 < p) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    |r|^(-p) ≤ exp (logWeight p r) := by
  rw [abs_of_pos hr.1,rpow_def_of_pos hr.1,exp_le_exp]
  let x := -log r
  have hx : 0 ≤ x := neg_nonneg.mpr (log_nonpos hr.1.le hr.2)
  have hpow : x ≤ (1+x)^3 := by nlinarith [sq_nonneg x, pow_nonneg hx 3]
  have hp' : p ≤ p/r^2 := (le_div_iff₀ (sq_pos_of_pos hr.1)).mpr
    (mul_le_of_le_one_right hp.le (by nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr hr.2),hr.2]))
  calc
    log r * -p = p*x := by dsimp [x]; ring
    _ ≤ p/r^2*(1+x)^3 := mul_le_mul hp' hpow hx (by positivity)
    _ = logWeight p r := by rfl

/-- A positive-energy or zero-energy normalized classical charged mode
has all inverse distance moments on the quartic chart. -/
theorem charged_mode_inverse_integrable {j E p : ℝ} (hj : j ≠ 0) (hE : 0 ≤ E) (hp : 0 < p)
    {u g : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) (hz : u 0 = 0)
    (hdu : ∀ x ∈ Ioo 0 1, HasDerivAt u (g x) x)
    (hdg : ∀ x ∈ Ioo 0 1, HasDerivAt g ((potential j x - E)*u x) x)
    (hn : (∫ r in Ioc (0:ℝ) 1,u r^2)=1) :
    IntegrableOn (fun r : ℝ => |r|^(-p)*u r^2) (Ioc 0 1) := by
  obtain ⟨_,_,bound⟩ := weighted_mode_spectral_bound hj hp
  exact (bound E hE u g hu hz hdu hdg hn _ (measurable_id.abs.pow_const _)
    (fun r => rpow_nonneg (abs_nonneg r) _) (fun _ hr => inv_weight hp hr)).1

theorem midpoint_probability {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hn : (∫ r in Ioc (0:ℝ) 1, u r^2)=1) : IsProbabilityMeasure (midpointLaw u) := by
  constructor
  rw [midpointLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal ((hu.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self),hn]
  · simp
  · exact ae_of_all _ (fun r => sq_nonneg (u r))

/-- For this midpoint probability the actual product of the two normal
heat transitions has a finite short-duration inverse moment of every
positive order, with the same radial draw across the source. -/
theorem charged_mode_short_return {j E a : ℝ} (hj : j ≠ 0) (hE : 0 ≤ E) (ha : 0 < a)
    {u g : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) (hz : u 0 = 0)
    (hdu : ∀ x ∈ Ioo 0 1, HasDerivAt u (g x) x)
    (hdg : ∀ x ∈ Ioo 0 1, HasDerivAt g ((potential j x - E)*u x) x)
    (hn : (∫ r in Ioc (0:ℝ) 1,u r^2)=1) :
    (∫⁻ r, shortReturn a r ∂midpointLaw u) < ⊤ := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hμ : ∀ᵐ r ∂midpointLaw u, r ∈ Ioc (0:ℝ) 1 :=
    (withDensity_absolutelyContinuous ν _).ae_le (ae_restrict_mem measurableSet_Ioc)
  apply (shared_midpoint_iff _ hμ ha).mpr
  have hi := charged_mode_inverse_integrable hj hE (mul_pos (by norm_num : (0:ℝ)<2) ha) hu hz hdu hdg hn
  have hr : AEMeasurable (fun r : ℝ => ENNReal.ofReal (u r^2)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hu.pow 2).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable
  unfold midpointLaw
  rw [lintegral_withDensity_eq_lintegral_mul₀ hr (by fun_prop)]
  have eq : (∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal (|r|^(-(2*a))*u r^2)) =
      ENNReal.ofReal (∫ r in Ioc (0:ℝ) 1, |r|^(-(2*a))*u r^2) :=
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun r => mul_nonneg (rpow_nonneg (abs_nonneg r) _) (sq_nonneg _))).symm
  apply lt_of_eq_of_lt _ (eq.trans_lt ENNReal.ofReal_lt_top)
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only [Pi.mul_apply]
  rw [abs_of_pos hr.1, ENNReal.ofReal_mul (rpow_nonneg hr.1.le _),neg_mul]
  exact mul_comm _ _

end UV.ChargedBridge
