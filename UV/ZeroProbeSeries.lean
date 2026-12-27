import UV.ZeroSectionMean
import Mathlib.Analysis.Complex.TaylorSeries

/-! For a fixed electric coefficient the photon test parameter has
an entire expansion. The sum over external test occurrences is
justified without convergence of the electric series. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks
open UV.CellSpectrum UV.ChargeGrowth UV.ResumeCurvatureDistributions UV.HeatLinkProbe
open UV.ExtendCurvaturePotential
namespace UV.HeatLinkMaxwell

variable {I : Type} [DecidableEq I] (d : HilbertBasis I ℂ (ChiralSpace periodBasis))
  {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (s : ℝ)
  {n : ℕ} (v w : Fin n → SpinSpace periodBasis) (φ : Fin 4 → SchwartzTest) (l : ℕ)

def minorJet (X : Sample) := response (fun e => fixedMinor d ha hm s e v w X) l

theorem minorJet_meas : AEStronglyMeasurable (minorJet d ha hm s v w l) (commonGaussian 4) := by
  have hi : Integrable (fun _ : Sample => (1:ℂ)) (commonGaussian 4) := integrable_const _
  have h := weighted_meas (J:=fun _ => 1) (fixed_minor_jets ha hm s d v w)
    (fun e => (fixed_minor_integrable d ha hm s e v w hi).aestronglyMeasurable) l 0
  apply (h.mul (show AEStronglyMeasurable (fun _ : Sample => (l.factorial:ℂ)⁻¹) (commonGaussian 4) from aestronglyMeasurable_const)).congr
  filter_upwards with X
  simp only [Pi.mul_apply,weighted,minorJet,response,div_eq_mul_inv,mul_one]

theorem absolute_exponential (a c : ℝ) (p : ℕ) :
    Integrable (fun X => fieldWeight a s X ^ p * Real.exp (c * |photonProbe φ X|))
      (commonGaussian 4) := by
  have he (b : ℝ) :
      Integrable (fun X => fieldWeight a s X ^ p * Real.exp (b * photonProbe φ X))
        (commonGaussian 4) := by
    simpa [insertion,Complex.norm_exp,Complex.mul_re] using insertion_moments s φ a 0 (b:ℂ) p
  apply ((he c).add (he (-c))).mono'
    ((field_weight_moments s a p).aestronglyMeasurable.mul
      (Real.continuous_exp.measurable.comp ((probe_measurable φ).abs.const_mul c)).aestronglyMeasurable)
  filter_upwards with X
  have hW := pow_nonneg (zero_le_one.trans (field_weight_one s a X)) p
  rw [Pi.mul_apply,Function.comp_apply,Real.norm_of_nonneg (mul_nonneg hW (Real.exp_pos _).le),Pi.add_apply]
  rcases le_total 0 (photonProbe φ X) with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (mul_nonneg hW (Real.exp_pos _).le)
  · rw [abs_of_nonpos h,mul_neg,←neg_mul]
    exact le_add_of_nonneg_left (mul_nonneg hW (Real.exp_pos _).le)

theorem minorJet_exponential (c : ℝ) :
    Integrable (fun X => ‖minorJet d ha hm s v w l X‖ * Real.exp (c*|photonProbe φ X|))
      (commonGaussian 4) := by
  obtain ⟨C,_,p,hp⟩ := (fixed_minor_jets ha hm s d v w).bound l
  apply (((absolute_exponential s φ a c p).const_mul C).div_const ‖(l.factorial:ℂ)‖).mono'
    ((minorJet_meas d ha hm s v w l).norm.mul
      (Real.continuous_exp.measurable.comp ((probe_measurable φ).abs.const_mul c)).aestronglyMeasurable)
  filter_upwards with X
  change ‖‖minorJet d ha hm s v w l X‖ * Real.exp (c*|photonProbe φ X|)‖ ≤
    C * (fieldWeight a s X ^ p * Real.exp (c * |photonProbe φ X|)) / ‖(l.factorial:ℂ)‖
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),minorJet,
    response,norm_div,div_mul_eq_mul_div,←mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hp X 0) (Real.exp_pos _).le) (norm_nonneg _)

theorem minorJet_integral (k : ℕ) (t : ℂ) :
    response (electricNumerator ha s v w φ k t d hm) l =
      ∫ X, marked (minorJet d ha hm s v w l) (photonProbe φ) k t X ∂commonGaussian 4 := by
  unfold response electricNumerator
  rw [(numerator_jets d ha hm s v w φ k t).2 l,←integral_div]
  simp only [marked,minorJet,response,insertion,div_mul_eq_mul_div,mul_assoc]

theorem probe_series (t : ℂ) :
    HasSum (fun k : ℕ => (k.factorial:ℂ)⁻¹ * (t^k *
      response (electricNumerator ha s v w φ k 0 d hm) l))
        (response (electricNumerator ha s v w φ 0 t d hm) l) := by
  have h := source_derivatives (minorJet_meas d ha hm s v w l)
    (probe_measurable φ) (fun c _ => minorJet_exponential d ha hm s v w φ l c)
  have hS := Complex.hasSum_taylorSeries_of_entire h.1 0 t
  simpa only [h.2,smul_eq_mul,sub_zero,minorJet_integral] using hS

end UV.HeatLinkMaxwell