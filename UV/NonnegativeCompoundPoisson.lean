import UV.FractionalLaplaceKernel
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Construction, normalization and exact Laplace transform of a compound
Poisson law with an arbitrary finite positive jump measure on the nonnegative
half-line. The construction uses a convergent sum of convolution powers. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
namespace UV

def nnLaplace (ν : Measure ℝ≥0) (u : ℝ) : ℝ :=
  ∫ τ : ℝ≥0, exp (-(τ : ℝ) * u) ∂ν

theorem nnLaplace_integrable (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    {u : ℝ} (hu : 0 ≤ u) : Integrable (fun τ : ℝ≥0 => exp (-(τ : ℝ) * u)) ν := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  exact Eventually.of_forall (fun τ => by
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr τ.coe_nonneg) hu))

theorem nnLaplace_nonneg (ν : Measure ℝ≥0) (u : ℝ) : 0 ≤ nnLaplace ν u :=
  integral_nonneg (fun _ => exp_nonneg _)

theorem nnLaplace_conv (ν μ : Measure ℝ≥0) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 ≤ u) : nnLaplace (ν ∗ μ) u = nnLaplace ν u * nnLaplace μ u := by
  unfold nnLaplace
  rw [integral_conv (nnLaplace_integrable (ν ∗ μ) hu)]
  simp only [NNReal.coe_add, neg_add, add_mul, exp_add, integral_const_mul, integral_mul_const]

def nnConvolutionPower (ν : Measure ℝ≥0) : ℕ → Measure ℝ≥0
  | 0 => Measure.dirac 0
  | n + 1 => ν ∗ nnConvolutionPower ν n

instance nnConvolutionPower_finite (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (n : ℕ) :
    IsFiniteMeasure (nnConvolutionPower ν n) := by
  induction n with
  | zero => exact inferInstanceAs (IsFiniteMeasure (Measure.dirac (0 : ℝ≥0)))
  | succ n ih =>
      letI := ih
      exact inferInstanceAs (IsFiniteMeasure (ν ∗ nnConvolutionPower ν n))

theorem nnConvolutionPower_mass (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (n : ℕ) :
    nnConvolutionPower ν n univ = (ν univ) ^ n := by
  induction n with
  | zero => simp [nnConvolutionPower]
  | succ n ih =>
      rw [nnConvolutionPower, Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ]
      simp only [preimage_univ]
      rw [← univ_prod_univ, Measure.prod_prod, ih, pow_succ']

theorem nnConvolutionPower_laplace (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    nnLaplace (nnConvolutionPower ν n) u = (nnLaplace ν u) ^ n := by
  induction n with
  | zero => simp [nnConvolutionPower, nnLaplace]
  | succ n ih => rw [nnConvolutionPower, nnLaplace_conv ν _ hu, ih, pow_succ']

def nnCompoundPoisson (ν : Measure ℝ≥0) : Measure ℝ≥0 :=
  Measure.sum (fun n : ℕ => ENNReal.ofReal (exp (-ν.real univ) / n.factorial) •
    nnConvolutionPower ν n)

theorem compoundPoisson_exponential_series (lam L : ℝ) :
    HasSum (fun n : ℕ => exp (-lam) / n.factorial * L ^ n) (exp (-lam + L)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ℝ L).mul_left (exp (-lam))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1
  ext n
  ring

theorem nnCompoundPoisson_mass (ν : Measure ℝ≥0) [IsFiniteMeasure ν] :
    nnCompoundPoisson ν univ = 1 := by
  have hlam : 0 ≤ ν.real univ := ENNReal.toReal_nonneg
  have hm : ν univ = ENNReal.ofReal (ν.real univ) :=
    (ENNReal.ofReal_toReal (measure_ne_top ν univ)).symm
  rw [nnCompoundPoisson, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, nnConvolutionPower_mass]
  rw [hm]
  simp_rw [← ENNReal.ofReal_pow hlam, ← ENNReal.ofReal_mul (by positivity :
    0 ≤ exp (-ν.real univ) / (Nat.factorial _ : ℝ))]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (compoundPoisson_exponential_series (ν.real univ) (ν.real univ)).summable,
    (compoundPoisson_exponential_series (ν.real univ) (ν.real univ)).tsum_eq]
  simp

instance nnCompoundPoisson_probability (ν : Measure ℝ≥0) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (nnCompoundPoisson ν) := ⟨nnCompoundPoisson_mass ν⟩

theorem nnCompoundPoisson_laplace (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    {u : ℝ} (hu : 0 ≤ u) :
    nnLaplace (nnCompoundPoisson ν) u = exp (nnLaplace ν u - ν.real univ) := by
  unfold nnLaplace
  rw [nnCompoundPoisson, integral_sum_measure (nnLaplace_integrable (nnCompoundPoisson ν) hu)]
  simp only [integral_smul_measure, smul_eq_mul]
  have hc (n : ℕ) : ENNReal.toReal (ENNReal.ofReal (exp (-ν.real univ) / n.factorial)) =
      exp (-ν.real univ) / n.factorial := ENNReal.toReal_ofReal (by positivity)
  simp_rw [hc]
  change (∑' n : ℕ, exp (-ν.real univ) / n.factorial *
    nnLaplace (nnConvolutionPower ν n) u) = _
  simp_rw [nnConvolutionPower_laplace ν hu]
  rw [(compoundPoisson_exponential_series (ν.real univ) (nnLaplace ν u)).tsum_eq]
  congr 1
  simp only [nnLaplace, neg_mul]
  ring

theorem nnCompoundPoisson_laplace_deficit (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    {u : ℝ} (hu : 0 ≤ u) :
    nnLaplace (nnCompoundPoisson ν) u =
      exp (-(∫ τ : ℝ≥0, 1 - exp (-(τ : ℝ) * u) ∂ν)) := by
  rw [nnCompoundPoisson_laplace ν hu,
    integral_sub (integrable_const (1 : ℝ)) (nnLaplace_integrable ν hu), integral_const]
  simp only [nnLaplace, smul_eq_mul, mul_one]
  congr 1
  ring

end UV
