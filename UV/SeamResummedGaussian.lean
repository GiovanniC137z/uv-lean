import UV.SeamResummedKhasminskii
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The inverse-radius insertion for the genuine five-dimensional free heat
kernel. Splitting near |y| ≤ s and using conservation of mass outside
gives a starting-point independent O(1/s) bound for s=2√t. -/
noncomputable section
namespace UV.SeamResummed
open Set Filter MeasureTheory Real Metric
open scoped Topology ENNReal NNReal

abbrev FiveSpace := EuclideanSpace ℝ (Fin 5)

private def nearInverse (s r : ℝ) := (Iic s).indicator (fun u : ℝ => u⁻¹) r

private theorem radial_near (s r : ℝ) :
    r^4*nearInverse s r = (Iic s).indicator (fun u : ℝ => u^3) r := by
  by_cases h : r ≤ s
  · simp only [nearInverse, indicator_of_mem (mem_Iic.mpr h)]
    by_cases hr : r = 0
    · simp [hr]
    field_simp
  · simp [nearInverse, h]

private theorem near_mass {s : ℝ} (hs : 0 < s) :
    Integrable (fun y : FiveSpace => nearInverse s ‖y‖) ∧
      (∫ y : FiveSpace, nearInverse s ‖y‖) = 5 * volume.real (ball (0:FiveSpace) 1) * (s^4/4) := by
  have com : Ioi (0:ℝ) ∩ Iic s = Ioc 0 s := rfl
  constructor
  · rw [integrable_fun_norm_addHaar (volume : Measure FiveSpace)]
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, radial_near]
    rw [IntegrableOn,integrable_indicator_iff measurableSet_Iic,IntegrableOn,Measure.restrict_restrict measurableSet_Iic,inter_comm,com]
    exact (continuous_id.pow 3).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · rw [integral_fun_norm_addHaar (volume : Measure FiveSpace) (nearInverse s)]
    simp only [finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,radial_near,setIntegral_indicator measurableSet_Iic,com]
    rw [←intervalIntegral.integral_of_le hs.le,integral_pow]
    norm_num
    ring

/-- The scale s is twice the square root of physical heat time. -/
def fiveHeatDensity (s : ℝ) (x y : FiveSpace) :=
  (π^((5:ℝ)/2)*s^5)⁻¹ * exp (-((s^2)⁻¹)*‖y-x‖^2)

private theorem five_gaussian_int {s : ℝ} (hs : 0 < s) (x : FiveSpace) :
    Integrable (fiveHeatDensity s x) ∧ (∫ y, fiveHeatDensity s x y) = 1 := by
  have b : 0 < (s^2)⁻¹ := by positivity
  have expInt : Integrable (fun y : FiveSpace => exp (-((s^2)⁻¹)*‖y‖^2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=FiveSpace) (b:=(((s^2)⁻¹:ℝ):ℂ)) b 0 0).norm
    convert h using 1
    funext y
    simp [Complex.norm_exp,Complex.mul_re,←Complex.ofReal_pow]
  refine ⟨(expInt.comp_sub_right x).const_mul _,?_⟩
  dsimp [fiveHeatDensity]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y : FiveSpace => exp (-((s^2)⁻¹)*‖y‖^2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm b,finrank_euclideanSpace_fin,div_inv_eq_mul,mul_rpow pi_pos.le (sq_nonneg _)]
  rw [←Real.rpow_natCast_mul hs.le]
  norm_num
  field_simp

private theorem five_nn {s : ℝ} (hs : 0 < s) (x y : FiveSpace) : 0 ≤ fiveHeatDensity s x y := by
  unfold fiveHeatDensity; positivity

/-- Absolute density-normalized bound for every centre x and positive width,
using the actual Euclidean norm in five dimensions. -/
theorem free_gaussian_inverse_radius {s : ℝ} (hs : 0 < s) (x : FiveSpace) :
    Integrable (fun y : FiveSpace => fiveHeatDensity s x y * ‖y‖⁻¹) ∧
      (∫ y : FiveSpace, fiveHeatDensity s x y * ‖y‖⁻¹) ≤
        (1 + 5*volume.real (ball (0:FiveSpace) 1)/(4*π^((5:ℝ)/2)))/s := by
  let N := (π^((5:ℝ)/2)*s^5)⁻¹
  have np : 0 ≤ N := by dsimp [N]; positivity
  obtain ⟨intN,massN⟩ := near_mass hs
  obtain ⟨intG,massG⟩ := five_gaussian_int hs x
  have cap (y : FiveSpace) : fiveHeatDensity s x y ≤ N :=
    mul_le_of_le_one_right np (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg s))) (sq_nonneg _)))
  have major (y : FiveSpace) : fiveHeatDensity s x y * ‖y‖⁻¹ ≤
      N*nearInverse s ‖y‖ + s⁻¹ * fiveHeatDensity s x y := by
    have g0 := five_nn hs x y
    by_cases h : ‖y‖ ≤ s
    · rw [nearInverse,indicator_of_mem (mem_Iic.mpr h)]
      exact (mul_le_mul_of_nonneg_right (cap y) (by positivity)).trans
        (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hs.le) g0))
    · simp only [nearInverse,indicator_of_notMem (show ‖y‖ ∉ Iic s from h),mul_zero,zero_add]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hs (le_of_not_ge h)) g0
  have sumI := (intN.const_mul N).add (intG.const_mul s⁻¹)
  have intAll : Integrable (fun y : FiveSpace => fiveHeatDensity s x y * ‖y‖⁻¹) :=
    sumI.mono' (by unfold fiveHeatDensity; fun_prop) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (five_nn hs x y) (by positivity))]; exact major y)
  refine ⟨intAll,(integral_mono intAll sumI major).trans_eq ?_⟩
  change (∫ y, N*nearInverse s ‖y‖ + s⁻¹*fiveHeatDensity s x y) = _
  rw [integral_add (intN.const_mul N) (intG.const_mul _),integral_const_mul,integral_const_mul,massN,massG]
  dsimp [N]
  field_simp
  ring

def fiveHeatLaw (t : ℝ) (x : FiveSpace) : Measure FiveSpace :=
  volume.withDensity (fun y => ENNReal.ofReal (fiveHeatDensity (2*sqrt t) x y))

theorem five_heat_probability {t : ℝ} (ht : 0 < t) (x : FiveSpace) : IsProbabilityMeasure (fiveHeatLaw t x) := by
  constructor
  have sp : 0 < 2*sqrt t := by positivity
  obtain ⟨hi,mass⟩ := five_gaussian_int sp x
  rw [fiveHeatLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (five_nn sp x)),mass,ENNReal.ofReal_one]

/-- A Dirichlet transition dominated by the five-dimensional free heat
measure inherits a uniform one-step Coulomb bound of the form C(1+t⁻¹⁄²).
The domination assumption does not require the killed transition to have
unit mass. -/
theorem dominated_heat_coulomb_step {t : ℝ} (ht : 0 < t) (x : FiveSpace)
    (K : Measure FiveSpace) (dom : K ≤ fiveHeatLaw t x) :
    (∫⁻ y, ENNReal.ofReal (1+‖y‖⁻¹) ∂K) ≤ ENNReal.ofReal
      (1+(1+5*volume.real (ball (0:FiveSpace) 1)/(4*π^((5:ℝ)/2)))/(2*sqrt t)) := by
  let s := 2*sqrt t
  have sp : 0 < s := by dsimp [s]; positivity
  obtain ⟨iG,g1⟩ := five_gaussian_int sp x
  obtain ⟨iC,c1⟩ := free_gaussian_inverse_radius sp x
  apply (lintegral_mono' dom (fun _ => le_rfl)).trans
  rw [fiveHeatLaw,lintegral_withDensity_eq_lintegral_mul volume
    (f:=fun y => ENNReal.ofReal (fiveHeatDensity (2*sqrt t) x y)) (by unfold fiveHeatDensity; fun_prop)
    (g:=fun y : FiveSpace => ENNReal.ofReal (1+‖y‖⁻¹)) (by fun_prop)]
  simp only [Pi.mul_apply]
  have eq (y : FiveSpace) : ENNReal.ofReal (fiveHeatDensity s x y) * ENNReal.ofReal (1+‖y‖⁻¹) =
      ENNReal.ofReal (fiveHeatDensity s x y + fiveHeatDensity s x y * ‖y‖⁻¹) := by
    rw [←ENNReal.ofReal_mul (five_nn sp x y)]; ring_nf
  simp_rw [show 2*sqrt t=s from rfl,eq]
  rw [←ofReal_integral_eq_lintegral_ofReal (f:=fun y => fiveHeatDensity s x y + fiveHeatDensity s x y*‖y‖⁻¹) (iG.add iC) (Eventually.of_forall
    fun y => add_nonneg (five_nn sp x y) (mul_nonneg (five_nn sp x y) (by positivity))),
    integral_add iG iC, g1]
  exact ENNReal.ofReal_le_ofReal (by linarith)


private theorem scaled_coulomb_step {b : ℝ} (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → ∀ (y : FiveSpace) (K : Measure FiveSpace), K ≤ fiveHeatLaw s y →
      (∫⁻ z, ENNReal.ofReal b * ENNReal.ofReal (1+‖z‖⁻¹) ∂K) ≤ ENNReal.ofReal (C*(1+(sqrt s)⁻¹)) := by
  let c := 1 + 5*volume.real (ball (0:FiveSpace) 1)/(4*π^((5:ℝ)/2))
  have cpos : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨b*(1+c),by positivity,?_⟩
  intro s hs y K dom
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have bd := dominated_heat_coulomb_step hs y K dom
  apply (mul_le_mul_left' bd (ENNReal.ofReal b)).trans
  rw [←ENNReal.ofReal_mul hb]
  apply ENNReal.ofReal_le_ofReal
  change b*(1+c/(2*sqrt s)) ≤ b*(1+c)*(1+(sqrt s)⁻¹)
  have pos := sqrt_pos_of_pos hs
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  rw [div_eq_mul_inv,mul_inv_rev]
  nlinarith [mul_nonneg cpos (inv_nonneg.mpr pos.le),inv_nonneg.mpr pos.le]

/-- A path process represented by ordered insertions of a heat semigroup
dominated by the free five-dimensional Gaussian has exponential moments
for the inverse-radius Coulomb occupation at every positive coupling.
The Hamiltonian or path identification is precisely the ordered moment
comparison, and the Dirichlet-to-free bound is kept separate. -/
theorem five_heat_occupation_exponential {Ω : Type*} [MeasurableSpace Ω] {T b : ℝ} (hT : 0 < T)
    (hb : 0 ≤ b) (K : ℝ → FiveSpace → Measure FiveSpace)
    (dom : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, K t x ≤ fiveHeatLaw t x)
    (μ : Measure Ω) (A : Ω → ℝ) (mA : Measurable A) (nn : ∀ ω, 0 ≤ A ω) (x : FiveSpace)
    (moments : ∀ n : ℕ, (∫⁻ ω, ENNReal.ofReal ((b*A ω)^n/(n.factorial:ℝ)) ∂μ) ≤
      orderedPotential K (fun y => ENNReal.ofReal b * ENNReal.ofReal (1+‖y‖⁻¹)) n T x) :
    Integrable (fun ω => exp (b*A ω)) μ := by
  obtain ⟨C,hC,bd⟩ := scaled_coulomb_step hb
  exact exponential_of_ordered_moments hT hC K _
    (fun s hs y => bd s hs.1 y _ (dom s hs y)) μ _ (measurable_const.mul mA)
    (fun ω => mul_nonneg hb (nn ω)) x moments

/-- The same five-dimensional free comparison bounds a ground-state slab
with both endpoint factors. No uniform bound on v(y)/v(x) is used. -/
theorem five_ground_occupation_exponential {Ω : Type*} [MeasurableSpace Ω] {T b : ℝ} (hT : 0 < T)
    (hb : 0 ≤ b) (K : ℝ → FiveSpace → Measure FiveSpace)
    (dom : ∀ t : ℝ, 0 < t → ∀ x, K t x ≤ fiveHeatLaw t x) (atZero : ∀ x, K 0 x univ ≤ 1)
    (start : Measure FiveSpace) [IsFiniteMeasure start] (w : FiveSpace → ℝ≥0∞) {c : ℝ≥0}
    (wmax : ∀ y, w y ≤ c) (E₀ : ℝ) (μ : Measure Ω) (A : Ω → ℝ) (mA : Measurable A)
    (nn : ∀ ω, 0 ≤ A ω)
    (moments : ∀ n : ℕ, (∫⁻ ω, ENNReal.ofReal ((b*A ω)^n/(n.factorial:ℝ)) ∂μ) ≤
      ENNReal.ofReal (exp (E₀*T)) * ∫⁻ x, endpointPotential K
        (fun y => ENNReal.ofReal b * ENNReal.ofReal (1+‖y‖⁻¹)) w n T x ∂start) :
    Integrable (fun ω => exp (b*A ω)) μ := by
  obtain ⟨C,hC,bd⟩ := scaled_coulomb_step hb
  apply ground_occupation_exponential hT hC K _ w
    (fun s hs x => bd s hs.1 x _ (dom s hs.1 x)) _ start wmax E₀ μ _
    (measurable_const.mul mA) (fun ω => mul_nonneg hb (nn ω)) moments
  intro t ht x
  obtain rfl|hp := eq_or_lt_of_le ht
  · exact atZero x
  letI := five_heat_probability hp x
  exact ((dom t hp x) univ).trans_eq measure_univ

end UV.SeamResummed
