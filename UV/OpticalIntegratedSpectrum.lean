import UV.OpticalHeatSpectralMass
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The full positive radial spectrum, simultaneously summed over every
transverse spin component and integrated over the spatial observation.
The measure applies to Lebesgue momentum and the counting law of the box. -/
noncomputable section
namespace UV.OpticalCurrentCone
open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace
open UV.ExpandedRadialOperator

variable {ι K σ H : Type*} [Countable ι] [Fintype σ] [MeasurableSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (b : HilbertBasis ι ℝ H) (E : ι → ℝ) (s : ℝ) (η : Measure K) (X : K → σ → H)

def integratedSpectrum : Measure ℝ :=
  (2:ℝ≥0∞) • Measure.sum (fun i => η.bind (fun k => radialSpectrum b E s (X k i)))

omit [Fintype σ] in
private theorem radialSpectrum_measurable (i : σ)
    (hx : ∀ i j, Measurable (fun k => ⟪b j,X k i⟫)) :
    Measurable (fun k => radialSpectrum b E s (X k i)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [radialSpectrum,Measure.sum_apply _ hA,Measure.smul_apply,smul_eq_mul]
  exact Measurable.ennreal_tsum (fun j => ((hx i j).pow_const 2).ennreal_ofReal.mul_const _)

variable (hx : ∀ i j, Measurable (fun k => ⟪b j,X k i⟫))

include hx

theorem integratedSpectrum_apply {A : Set ℝ} (hA : MeasurableSet A) :
    integratedSpectrum b E s η X A = 2*∫⁻ k, ∑ i, radialSpectrum b E s (X k i) A ∂η := by
  rw [integratedSpectrum, Measure.smul_apply,Measure.sum_apply _ hA,smul_eq_mul,tsum_fintype]
  simp only [Measure.bind_apply hA (radialSpectrum_measurable b E s X _ hx).aemeasurable]
  rw [lintegral_finset_sum' (f:=fun i k => radialSpectrum b E s (X k i) A) Finset.univ (fun i _ => ((Measure.measurable_coe hA).comp
    (radialSpectrum_measurable b E s X i hx)).aemeasurable)]

theorem integratedSpectrum_mass :
    integratedSpectrum b E s η X univ = 2*∫⁻ k, ∑ i, ENNReal.ofReal (‖X k i‖^2) ∂η := by
  rw [integratedSpectrum_apply b E s η X hx MeasurableSet.univ]
  simp only [radialSpectrum_mass]

theorem integratedSpectrum_eigen_atom
    (G : H →L[ℝ] H) (hsym : ∀ x y, ⟪G x,y⟫ = ⟪x,G y⟫)
    (hb : ∀ i, G (b i) = (E i)⁻¹ • b i) (g : H) {e : ℝ}
    (hg : G g = e⁻¹ • g) (hunit : ‖g‖=1) :
    2*(∫⁻ k, ∑ i, ENNReal.ofReal (⟪g,X k i⟫^2) ∂η) ≤ integratedSpectrum b E s η X {s+e} := by
  rw [integratedSpectrum_apply b E s η X hx (measurableSet_singleton _)]
  gcongr with k i
  exact radialSpectrum_eigen_atom b E s G hsym hb _ g hg hunit

theorem integratedSpectrum_finite (hI : ∀ i, Integrable (fun k => ‖X k i‖^2) η) :
    IsFiniteMeasure (integratedSpectrum b E s η X) := by
  constructor
  rw [integratedSpectrum_mass b E s η X hx, lintegral_finset_sum' _ (fun i _ =>
    (hI i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.sum_lt_top.mpr fun i _ =>
    lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable (hI i).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mpr (hI i)))

omit hx [Countable ι] in
theorem opticalHeatBound (he : ∀ j, 0≤E j) {t : ℝ} (ht : 0≤t) (j : ι) :
    ‖exp (-t*E j)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (he j)

/-- The Laplace transform of this same integrated positive measure gives the
two spin copies of the heat matrix element, with its full carrier shift. -/
theorem integratedSpectrum_laplace (he : ∀ j, 0≤E j) {t : ℝ} (ht : 0≤t)
    (hI : ∀ i, Integrable (fun k => ‖X k i‖^2) η) :
    (∫ y, exp (-t*y) ∂integratedSpectrum b E s η X) =
      2*∑ i, ∫ k, exp (-t*s)*⟪X k i, spectralMultiplier b (fun j => exp (-t*E j))
        (opticalHeatBound E he ht) (X k i)⟫ ∂η := by
  let F := fun y : ℝ => ENNReal.ofReal (exp (-t*y))
  let a := fun i k => ∫⁻ y, F y ∂radialSpectrum b E s (X k i)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have ma (i) : Measurable (a i) :=
    (Measure.measurable_lintegral hF).comp (radialSpectrum_measurable b E s X i hx)
  have hb (i k) : a i k ≤ ENNReal.ofReal (exp (-t*s))*ENNReal.ofReal (‖X k i‖^2) := by
    rw [← radialSpectrum_mass b E s (X k i), ←lintegral_const]
    apply lintegral_mono_ae
    apply Measure.ae_sum_iff.mpr
    intro j
    apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (he j)) (neg_nonpos.mpr ht)))
  have ha (i k) : a i k < ⊤ := (hb i k).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hfin (i) : (∫⁻ k, a i k ∂η)<⊤ := by
    apply (lintegral_mono (hb i)).trans_lt
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable (hI i).aestronglyMeasurable
        (ae_of_all _ fun _ => sq_nonneg _)).mpr (hI i)))
  have hi (i k) : (a i k).toReal = exp (-t*s)*⟪X k i,spectralMultiplier b (fun j => exp (-t*E j))
      (opticalHeatBound E he ht) (X k i)⟫ := by
    rw [←radialSpectrum_laplace b E s he _ ht]
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (exp_pos (-t*y)).le)
      (by fun_prop)).symm
  have hull : (∫⁻ y, F y ∂integratedSpectrum b E s η X) = 2 * ∑ i, ∫⁻ k, a i k ∂η := by
    rw [integratedSpectrum,lintegral_smul_measure,lintegral_sum_measure,tsum_fintype,smul_eq_mul]
    simp only [Measure.lintegral_bind (radialSpectrum_measurable b E s X _ hx).aemeasurable hF.aemeasurable]
    rfl
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (exp_pos _).le) (by fun_prop)]
  change (∫⁻ y, F y ∂integratedSpectrum b E s η X).toReal = _
  rw [hull,ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_sum (fun i _ => (hfin i).ne)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_toReal (ma i).aemeasurable (ae_of_all _ (ha i))]
  exact integral_congr_ae (ae_of_all _ (hi i))

end UV.OpticalCurrentCone
