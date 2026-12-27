import UV.ZeroMaxwellRate
import UV.ZeroJetIntegral

/-! Smooth real-charge dependence under the full fixed-width Maxwell
law. A single positive partition normalizes the vacuum, the inverse
minors and each complex photon derivative. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks
open UV.ChargeGrowth UV.ResumeCurvatureDistributions UV.ExtendCurvaturePotential
open UV.HeatLinkProbe
open scoped ContDiff
namespace UV.HeatLinkMaxwell

variable {I : Type} [DecidableEq I] (d : HilbertBasis I ℂ (ChiralSpace periodBasis))
  {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (s : ℝ)
  {n : ℕ} (v w : Fin n → SpinSpace periodBasis) (φ : Fin 4 → SchwartzTest)

def insertion (k : ℕ) (t : ℂ) (X : Sample) :=
  (photonProbe φ X : ℂ)^k * Complex.exp (t * (photonProbe φ X : ℂ))

theorem insertion_moments (a : ℝ) (k : ℕ) (t : ℂ) (l : ℕ) :
    Integrable (fun X => fieldWeight a s X ^ l * ‖insertion φ k t X‖) (commonGaussian 4) := by
  have hi : Integrable (insertion φ k t) (commonGaussian 4) := photon_moment_integrable φ _ _
  have h2 : Integrable (fun X => ‖insertion φ k t X‖ ^ 2) (commonGaussian 4) := by
    have he (X) : ‖insertion φ k t X‖ ^ 2 = ‖insertion φ (k+k) (t+t) X‖ := by
      rw [← norm_pow]
      unfold insertion
      rw [mul_pow,sq,sq,pow_add,add_mul,Complex.exp_add]
    simp_rw [he]
    exact (photon_moment_integrable φ (k+k) (t+t)).norm
  have h1 : Integrable (fun X => (fieldWeight a s X ^ l)^2) (commonGaussian 4) := by
    simp_rw [← pow_mul]
    exact field_weight_moments s a _
  refine (h1.add h2).mono' ((field_weight_moments s a l).aestronglyMeasurable.mul
    hi.norm.aestronglyMeasurable) ?_
  filter_upwards with X
  have hp : 0 ≤ fieldWeight a s X := zero_le_one.trans (field_weight_one s a X)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp l) (norm_nonneg _)),Pi.add_apply]
  nlinarith only [sq_nonneg (fieldWeight a s X ^ l - ‖insertion φ k t X‖),
    sq_nonneg (fieldWeight a s X ^ l),sq_nonneg ‖insertion φ k t X‖]

theorem partition_jets (m : ℝ) :
    let z := fun e => (fixedPartition d ha s e m : ℂ)
    ContDiff ℝ ∞ z ∧ ∀ l, iteratedDeriv l z = fun e =>
      ∫ X, iteratedDeriv l (fun t => (fixedWeight d ha s t m X : ℂ)) e ∂commonGaussian 4 := by
  have h (t : ℝ) : AEStronglyMeasurable
      (fun X => (fixedWeight d ha s t m X : ℂ) * 1) (commonGaussian 4) := by
    simp only [mul_one]
    exact (Complex.continuous_ofReal.measurable.comp (fixed_measurable d ha s t m)).aestronglyMeasurable
  have hi (k : ℕ) : Integrable (fun X => fieldWeight a s X ^ k * ‖(1:ℂ)‖)
      (commonGaussian 4) := by
    simpa using field_weight_moments s a k
  simpa only [fixedPartition,mul_one,integral_complex_ofReal] using
    mean_jets (J:=fun _ => 1) (fixed_weight_jets ha s d m) h hi

theorem numerator_jets (k : ℕ) (t : ℂ) :
    let z := fun e => ∫ X, fixedMinor d ha hm s e v w X * insertion φ k t X ∂commonGaussian 4
    ContDiff ℝ ∞ z ∧ ∀ l, iteratedDeriv l z = fun e =>
      ∫ X, iteratedDeriv l (fun y => fixedMinor d ha hm s y v w X) e *
        insertion φ k t X ∂commonGaussian 4 :=
  mean_jets (fixed_minor_jets ha hm s d v w) (fun e => (fixed_minor_integrable d ha hm s e v w
    (photon_moment_integrable φ k t)).aestronglyMeasurable) (insertion_moments s φ a k t)

theorem mixed_charge_smooth (k : ℕ) (t : ℂ) :
    ContDiff ℝ ∞ (fun e => iteratedDeriv k (fixedSource d ha hm s e v w φ) t) := by
  have h := (numerator_jets d ha hm s v w φ k t).1.mul ((partition_jets d ha s m).1.inv
    (fun e => Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (fixed_partition d ha hm s e).2.1).ne'))
  have he (e : ℝ) : iteratedDeriv k (fixedSource d ha hm s e v w φ) t =
      (∫ X, fixedMinor d ha hm s e v w X * insertion φ k t X ∂commonGaussian 4) /
        (fixedPartition d ha s e m : ℂ) := by
    rw [(fixed_source_entire d ha hm s e v w φ).2 k]
    simp only [marked,fixedCoefficient,insertion,div_mul_eq_mul_div,integral_div,mul_assoc]
  simp_rw [he]
  simpa only [div_eq_mul_inv] using h

theorem real_charge_smooth (t : ℂ) :
    ContDiff ℝ ∞ (fun e => fixedSource d ha hm s e v w φ t) := by
  simpa only [iteratedDeriv_zero] using mixed_charge_smooth d ha hm s v w φ 0 t

end UV.HeatLinkMaxwell