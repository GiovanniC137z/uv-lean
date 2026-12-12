import UV.HeatLinkFixedSource

/-! Normalize once by the common partition. The complex parameter t
couples to a linear photon probe. It is independent of the real charge e.
Each charged coefficient is evaluated as a determinant of inverse pairings. -/
noncomputable section
open MeasureTheory Real UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkDeterminant
open UV.HeatLinkProbe UV.ResumeCurvatureDistributions UV.ExtendCurvaturePotential
namespace UV.HeatLinkMaxwell
variable {I : Type} [DecidableEq I] (d : HilbertBasis I ℂ (ChiralSpace periodBasis))
  {a m : ℝ} (ha : 0<a) (hm : 0<m) (s e : ℝ)
  {n : ℕ} (v w : Fin n → SpinSpace periodBasis) (φ : Fin 4 → SchwartzTest)

theorem basis_fixed_weight {J : Type} [DecidableEq J] (f : HilbertBasis J ℂ (ChiralSpace periodBasis))
    (m : ℝ) : fixedWeight d ha s e m = fixedWeight f ha s e m := by
  funext X
  exact chiral_basis_independent d f (hopping false periodBasis ha e m
    (field_smooth s ha X).continuous) (SlabKernel.operator_square_columns _ _ _)
    (SlabKernel.operator_square_columns _ _ _)

def fixedCoefficient (X : Sample) :=
  fixedMinor d ha hm s e v w X / (fixedPartition d ha s e m : ℂ)

def fixedSource (t : ℂ) :=
  ∫ X, fixedCoefficient d ha hm s e v w X * Complex.exp (t * (photonProbe φ X : ℂ)) ∂commonGaussian 4

theorem fixed_source_eq (t : ℂ) :
    fixedSource d ha hm s e v w φ t =
    (∫ X, fixedMinor d ha hm s e v w X * Complex.exp (t * (photonProbe φ X : ℂ)) ∂commonGaussian 4) /
      (fixedPartition d ha s e m : ℂ) := by
  simp only [fixedSource,fixedCoefficient,div_mul_eq_mul_div,integral_div]

theorem fixed_source_normalized :
    fixedSource d ha hm s e (n:=0) Fin.elim0 Fin.elim0 φ 0 = 1 := by
  have hp := (fixed_partition d ha hm s e).2.1
  have hne : (fixedPartition d ha s e m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hp).ne'
  rw [fixed_source_eq]
  simp only [fixedMinor,openMinor,Matrix.det_isEmpty,mul_one,zero_mul,Complex.exp_zero,
    integral_complex_ofReal]
  exact div_self hne

theorem fixed_source_integrable (t : ℂ) :
    Integrable (fun X => fixedMinor d ha hm s e v w X * Complex.exp (t * (photonProbe φ X : ℂ)))
      (commonGaussian 4) := by
  apply fixed_minor_integrable
  apply (gaussian_exp_abs (probe_measurable φ) (photon_probe_law φ) ‖t‖).mono'
  · exact (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (probe_measurable φ)).const_mul t)).aestronglyMeasurable
  filter_upwards with X
  rw [Complex.norm_exp]
  exact exp_le_exp.mpr ((Complex.re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]))

theorem fixed_source_entire :
    Differentiable ℂ (fixedSource d ha hm s e v w φ) ∧
    ∀ k, iteratedDeriv k (fixedSource d ha hm s e v w φ) = fun t =>
      ∫ X, marked (fixedCoefficient d ha hm s e v w) (photonProbe φ) k t X ∂commonGaussian 4 := by
  let μ := commonGaussian 4
  let C := (fixedPartition d ha s e m : ℂ)
  have hJ (J : Sample → ℂ) (h : Integrable J μ) :
      Integrable (fun X => fixedCoefficient d ha hm s e v w X * J X) μ := by
    simp only [fixedCoefficient,div_mul_eq_mul_div]
    exact (fixed_minor_integrable d ha hm s e v w h).div_const C
  have hi : Integrable (fixedCoefficient d ha hm s e v w) μ := by
    simpa only [mul_one] using hJ _ (integrable_const (1:ℂ))
  have hcap (c : ℝ) (_ : 0≤c) :
      Integrable (fun X => ‖fixedCoefficient d ha hm s e v w X‖ * exp (c*|photonProbe φ X|)) μ := by
    have h := hJ _ (Complex.ofRealCLM.integrable_comp
      (gaussian_exp_abs (probe_measurable φ) (photon_probe_law φ) c))
    simpa only [Complex.ofRealCLM_apply,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le,Function.comp_apply] using h.norm
  simpa only [fixedSource,marked,pow_zero,mul_one] using
    source_derivatives hi.aestronglyMeasurable (probe_measurable φ) hcap

end UV.HeatLinkMaxwell
