import UV.CompletionDiracMaxwellField
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! Identification of the constructed Maxwell Fourier law.

The weighted Hilbert-space series recovers ordinary independent complex
Gaussian coordinates almost surely. The opposite-mode half pairing has
unit bilinear covariance, and the explicit transverse projection gives
the zero-mode-fixed covariance Π(p)/|p|² on the reference integer torus.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal NNReal

namespace UV.ExpandedFredholm

def maxwellRawGaussianCoefficient (p : MaxwellMomentum) (μ : Fin 4)
    (ω : MaxwellGaussianSample) : ℂ :=
  (ω ((p, μ), 0) : ℂ) + Complex.I * (ω ((p, μ), 1) : ℂ)

theorem maxwell_coefficient_seed_term (L : ℝ) (p : MaxwellMomentum) (μ : Fin 4)
    (j : MaxwellGaussianIndex) (ω : MaxwellGaussianSample) :
    maxwellCoefficientMap L p μ (maxwellGaussianSeedTerm L j ω) =
      if j.1 = (p, μ) then
        (if j.2 = 0 then (ω j : ℂ) else Complex.I * (ω j : ℂ)) else 0 := by
  rw [maxwell_coefficient_map_apply]
  unfold maxwellCoefficient maxwellGaussianSeedTerm
  by_cases hj : j.1 = (p, μ)
  · rw [if_pos hj, hj, lp.single_apply_self]
    have he : (Real.exp (L * ‖maxwellMomentum p‖ / 4) : ℂ) *
        (maxwellPoisson (L / 4) p : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, maxwellPoisson, ← Real.exp_add]
      have hz : L * ‖maxwellMomentum p‖ / 4 + -(L / 4) * ‖maxwellMomentum p‖ = 0 := by ring
      rw [hz, Real.exp_zero, Complex.ofReal_one]
    rw [← mul_assoc, he, one_mul]
  · rw [if_neg hj, lp.single_apply_ne _ _ _ (Ne.symm hj), mul_zero]

/-- All recovered Fourier coordinates agree simultaneously almost
surely with the explicit real/imaginary Gaussian pair. -/
theorem maxwell_gaussian_seed_coordinates {L : ℝ} (hL : 0 < L) :
    ∀ᵐ ω ∂maxwellGaussianMeasure, ∀ p μ,
      maxwellCoefficientMap L p μ (maxwellGaussianSeed L ω) =
        maxwellRawGaussianCoefficient p μ ω := by
  filter_upwards [maxwell_gaussian_seed_ae_summable hL] with ω hω
  intro p μ
  have hs := (maxwellCoefficientMap L p μ).summable hω.of_norm
  rw [maxwellGaussianSeed, (maxwellCoefficientMap L p μ).map_tsum hω.of_norm,
    hs.tsum_prod]
  simp only [maxwell_coefficient_seed_term, tsum_fintype]
  rw [tsum_eq_single (p, μ)]
  · simp [maxwellRawGaussianCoefficient, Fin.sum_univ_two]
  · intro q hq
    simp [hq]

theorem maxwell_gaussian_coordinates_independent :
    iIndepFun (fun j (ω : MaxwellGaussianSample) => ω j) maxwellGaussianMeasure := by
  unfold maxwellGaussianMeasure
  exact iIndepFun_infinitePi (X := fun _ : MaxwellGaussianIndex => id)
    (fun _ => measurable_id)

theorem maxwell_gaussian_coordinate_integrable (j : MaxwellGaussianIndex) :
    Integrable (fun ω : MaxwellGaussianSample => ω j) maxwellGaussianMeasure := by
  have hi : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have h := (measurePreserving_eval_infinitePi
    (fun _ : MaxwellGaussianIndex => gaussianReal 0 1) j).integrable_comp_of_integrable hi
  simpa only [Function.comp_def, id_eq] using h

theorem maxwell_gaussian_coordinate_square_integrable (j : MaxwellGaussianIndex) :
    Integrable (fun ω : MaxwellGaussianSample => (ω j) ^ 2) maxwellGaussianMeasure := by
  have h2 : MemLp (id : ℝ → ℝ) (2 : ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal 2
  have hs : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
      h2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have h := (measurePreserving_eval_infinitePi
    (fun _ : MaxwellGaussianIndex => gaussianReal 0 1) j).integrable_comp_of_integrable hs
  simpa only [Function.comp_def] using h

theorem maxwell_gaussian_coordinate_pair_integrable (i j : MaxwellGaussianIndex) :
    Integrable (fun ω : MaxwellGaussianSample => ω i * ω j) maxwellGaussianMeasure := by
  by_cases h : i = j
  · subst j
    simpa only [pow_two] using maxwell_gaussian_coordinate_square_integrable i
  · exact (maxwell_gaussian_coordinates_independent.indepFun h).integrable_mul
      (maxwell_gaussian_coordinate_integrable i) (maxwell_gaussian_coordinate_integrable j)

theorem maxwell_gaussian_coordinate_mean_zero (j : MaxwellGaussianIndex) :
    (∫ ω : MaxwellGaussianSample, ω j ∂maxwellGaussianMeasure) = 0 := by
  simpa only [id_eq, integral_id_gaussianReal] using
    maxwell_gaussian_coordinate_integral j id measurable_id.stronglyMeasurable

theorem maxwell_gaussian_coordinate_pair_integral (i j : MaxwellGaussianIndex) :
    (∫ ω : MaxwellGaussianSample, ω i * ω j ∂maxwellGaussianMeasure) =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    simp_rw [← pow_two]
    rw [maxwell_gaussian_coordinate_integral i
      (fun x : ℝ => x ^ 2) (continuous_id.pow 2).stronglyMeasurable]
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (X := fun x : ℝ => x) (μ := gaussianReal 0 1)
      measurable_id.aemeasurable] at hv
    simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hv
  · rw [if_neg h]
    rw [(maxwell_gaussian_coordinates_independent.indepFun h).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      maxwell_gaussian_coordinate_mean_zero i, zero_mul]

/-- The exact Gaussian distribution of every finite real linear probe
of the underlying countable independent coordinate family. -/
theorem maxwell_gaussian_finite_probe_law (s : Finset MaxwellGaussianIndex)
    (c : MaxwellGaussianIndex → ℝ) :
    maxwellGaussianMeasure.map (fun ω => ∑ j ∈ s, c j * ω j) =
      gaussianReal 0 (∑ j ∈ s, (⟨(c j) ^ 2, sq_nonneg _⟩ : ℝ≥0)) := by
  classical
  have hind := maxwell_gaussian_coordinates_independent.comp
    (fun j x => c j * x) (fun _ => measurable_const.mul measurable_id)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hci : maxwellGaussianMeasure.map (fun ω => c i * ω i) =
        gaussianReal 0 (⟨(c i) ^ 2, sq_nonneg _⟩ : ℝ≥0) := by
      have h := congrArg (Measure.map (fun x : ℝ => c i * x))
        (maxwell_gaussian_coordinate_law i)
      rw [Measure.map_map (g := fun x : ℝ => c i * x)
          (f := fun ω : MaxwellGaussianSample => ω i)
          (measurable_const.mul measurable_id) (measurable_pi_apply i),
        gaussianReal_map_const_mul] at h
      simpa only [Function.comp_def, mul_zero, mul_one] using h
    have hsi : maxwellGaussianMeasure.map (∑ j ∈ s, fun ω => c j * ω j) =
        gaussianReal 0 (∑ j ∈ s, (⟨(c j) ^ 2, sq_nonneg _⟩ : ℝ≥0)) := by
      simpa only [Finset.sum_fn] using ih
    have hsum := gaussianReal_add_gaussianReal_of_indepFun
      (hind.indepFun_finset_sum_of_notMem
        (fun j => measurable_const.mul (measurable_pi_apply j)) hi).symm
      hci hsi
    have he : ((fun ω : MaxwellGaussianSample => c i * ω i) +
        ∑ j ∈ s, fun ω => c j * ω j) =
        fun ω => c i * ω i + ∑ j ∈ s, c j * ω j := by
      funext ω
      simp only [Pi.add_apply, Finset.sum_apply]
    simpa only [Function.comp_def, he, Finset.sum_insert hi, zero_add] using hsum

/-- Repeated labels in a finite probe are collected before its Gaussian
law is computed; no independence of repeated coordinates is asserted. -/
theorem maxwell_gaussian_indexed_probe_law {K : Type*} [Fintype K]
    (s : K → MaxwellGaussianIndex) (a : K → ℝ) :
    ∃ v : ℝ≥0, maxwellGaussianMeasure.map
      (fun ω => ∑ k, a k * ω (s k)) = gaussianReal 0 v := by
  classical
  let S := Finset.univ.image s
  let c : MaxwellGaussianIndex → ℝ := fun j => ∑ k, if s k = j then a k else 0
  have he (ω : MaxwellGaussianSample) :
      (∑ j ∈ S, c j * ω j) = ∑ k, a k * ω (s k) := by
    simp only [c, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    have hk : s k ∈ S := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    simp only [ite_mul, zero_mul]
    simp [hk]
  refine ⟨∑ j ∈ S, (⟨(c j) ^ 2, sq_nonneg _⟩ : ℝ≥0), ?_⟩
  simpa only [he] using maxwell_gaussian_finite_probe_law S c

theorem maxwell_gaussian_complex_linear_pair_integrable {K T : Type*}
    [Fintype K] [Fintype T] (s : K → MaxwellGaussianIndex)
    (t : T → MaxwellGaussianIndex) (a : K → ℂ) (b : T → ℂ) :
    Integrable (fun ω : MaxwellGaussianSample =>
      (∑ i, a i * (ω (s i) : ℂ)) * (∑ j, b j * (ω (t j) : ℂ)))
      maxwellGaussianMeasure := by
  simp_rw [Fintype.sum_mul_sum, mul_mul_mul_comm, ← Complex.ofReal_mul]
  exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    (maxwell_gaussian_coordinate_pair_integrable (s i) (t j)).ofReal.const_mul (a i * b j)))

theorem maxwell_gaussian_complex_linear_pair_integral {K T : Type*}
    [Fintype K] [Fintype T] (s : K → MaxwellGaussianIndex)
    (t : T → MaxwellGaussianIndex) (a : K → ℂ) (b : T → ℂ) :
    (∫ ω : MaxwellGaussianSample,
      (∑ i, a i * (ω (s i) : ℂ)) * (∑ j, b j * (ω (t j) : ℂ))
        ∂maxwellGaussianMeasure) =
      ∑ i, ∑ j, (a i * b j) * (if s i = t j then 1 else 0) := by
  let f (i : K) (j : T) (ω : MaxwellGaussianSample) : ℂ :=
    (a i * b j) * ((ω (s i) * ω (t j) : ℝ) : ℂ)
  have hi (i j) : Integrable (f i j) maxwellGaussianMeasure :=
    (maxwell_gaussian_coordinate_pair_integrable (s i) (t j)).ofReal.const_mul _
  have he (ω : MaxwellGaussianSample) :
      (∑ i, a i * (ω (s i) : ℂ)) * (∑ j, b j * (ω (t j) : ℂ)) =
        ∑ i, ∑ j, f i j ω := by
    simp only [Fintype.sum_mul_sum, f, Complex.ofReal_mul, mul_mul_mul_comm]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hi _ j)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (∫ ω, f i j ω ∂maxwellGaussianMeasure) =
      (a i * b j) * (∫ ω : MaxwellGaussianSample,
        ((ω (s i) * ω (t j) : ℝ) : ℂ) ∂maxwellGaussianMeasure) from integral_const_mul _ _,
    integral_complex_ofReal, maxwell_gaussian_coordinate_pair_integral]
  split <;> simp

def maxwellRealityGaussianSlot (p : MaxwellMomentum) (μ : Fin 4)
    (a : Bool × Fin 2) : MaxwellGaussianIndex :=
  (((if a.1 then -p else p), μ), a.2)

def maxwellRealityGaussianPhase (a : Bool × Fin 2) : ℂ :=
  (1 / 2) * (if a.2 = 0 then 1 else if a.1 then -Complex.I else Complex.I)

def maxwellRealityGaussianCoefficient (p : MaxwellMomentum) (μ : Fin 4)
    (ω : MaxwellGaussianSample) : ℂ :=
  ∑ a, maxwellRealityGaussianPhase a * (ω (maxwellRealityGaussianSlot p μ a) : ℂ)

theorem maxwell_reality_gaussian_eq_pair (p : MaxwellMomentum) (μ : Fin 4)
    (ω : MaxwellGaussianSample) :
    maxwellRealityGaussianCoefficient p μ ω =
      (maxwellRawGaussianCoefficient p μ ω +
        conj (maxwellRawGaussianCoefficient (-p) μ ω)) / 2 := by
  simp [maxwellRealityGaussianCoefficient, maxwellRealityGaussianSlot,
    maxwellRealityGaussianPhase, maxwellRawGaussianCoefficient,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem maxwell_gaussian_seed_reality_coordinates {L : ℝ} (hL : 0 < L) :
    ∀ᵐ ω ∂maxwellGaussianMeasure, ∀ p μ,
      maxwellRealityCoefficientMap L p μ (maxwellGaussianSeed L ω) =
        maxwellRealityGaussianCoefficient p μ ω := by
  filter_upwards [maxwell_gaussian_seed_coordinates hL] with ω hω
  intro p μ
  rw [maxwell_reality_coefficient_apply, maxwell_reality_gaussian_eq_pair]
  have hc (q : MaxwellMomentum) :
      maxwellCoefficient L q μ (maxwellGaussianSeed L ω) =
        maxwellRawGaussianCoefficient q μ ω := hω q μ
  rw [hc p, hc (-p)]

theorem maxwell_reality_gaussian_pair_integrable (p q : MaxwellMomentum) (μ ν : Fin 4) :
    Integrable (fun ω => maxwellRealityGaussianCoefficient p μ ω *
      maxwellRealityGaussianCoefficient q ν ω) maxwellGaussianMeasure :=
  maxwell_gaussian_complex_linear_pair_integrable (maxwellRealityGaussianSlot p μ)
    (maxwellRealityGaussianSlot q ν) maxwellRealityGaussianPhase maxwellRealityGaussianPhase

/-- Each of the raw real and imaginary coordinates has variance one.
The half pairing gives exactly unit opposite-mode covariance, including
the repeated-label normalization at the subsequently deleted zero mode. -/
theorem maxwell_reality_gaussian_covariance (p q : MaxwellMomentum) (μ ν : Fin 4) :
    (∫ ω, maxwellRealityGaussianCoefficient p μ ω *
      maxwellRealityGaussianCoefficient q ν ω ∂maxwellGaussianMeasure) =
      if p = -q ∧ μ = ν then 1 else 0 := by
  classical
  unfold maxwellRealityGaussianCoefficient
  rw [maxwell_gaussian_complex_linear_pair_integral]
  by_cases hμν : μ = ν
  · subst ν
    simp [maxwellRealityGaussianSlot, maxwellRealityGaussianPhase,
      Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq,
      neg_eq_iff_eq_neg]
    all_goals ring_nf
    all_goals simp only [Complex.I_sq]
    all_goals
      split_ifs <;> norm_num
  · simp [maxwellRealityGaussianSlot, maxwellRealityGaussianPhase,
      Prod.mk.injEq, hμν]

theorem maxwell_momentum_norm_sq (p : MaxwellMomentum) :
    ‖maxwellMomentum p‖ ^ 2 = ∑ a : Fin 4, (p a : ℝ) ^ 2 := by
  simpa only [maxwellMomentum, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using
    EuclideanSpace.norm_sq_eq (maxwellMomentum p)

/-- Idempotence of the exact component projector, proved from the
Euclidean momentum norm rather than assumed as a covariance identity. -/
theorem maxwell_transverse_entry_gram (p : MaxwellMomentum) (μ ν : Fin 4) :
    (∑ a, maxwellTransverseEntry p μ a * maxwellTransverseEntry p ν a) =
      maxwellTransverseEntry p μ ν := by
  classical
  by_cases hp : p = 0
  · simp [hp, maxwellTransverseEntry]
  let r := ‖maxwellMomentum p‖ ^ 2
  have hr : r ≠ 0 := pow_ne_zero 2
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (maxwell_nonzero_momentum_gap hp)))
  have hpsq : (∑ a : Fin 4, (p a : ℝ) ^ 2) = r :=
    (maxwell_momentum_norm_sq p).symm
  have hdd : (∑ a : Fin 4, (if μ = a then (1 : ℝ) else 0) *
      (if ν = a then 1 else 0)) = if μ = ν then 1 else 0 := by
    simp
  have hdq : (∑ a : Fin 4, (if μ = a then (1 : ℝ) else 0) *
      ((p ν : ℝ) * (p a : ℝ) / r)) = (p ν : ℝ) * (p μ : ℝ) / r := by
    simp [ite_mul]
  have hqd : (∑ a : Fin 4, ((p μ : ℝ) * (p a : ℝ) / r) *
      (if ν = a then (1 : ℝ) else 0)) = (p μ : ℝ) * (p ν : ℝ) / r := by
    simp [mul_ite]
  simp only [maxwellTransverseEntry, if_neg hp]
  change (∑ a, ((if μ = a then (1 : ℝ) else 0) - (p μ : ℝ) * (p a : ℝ) / r) *
    ((if ν = a then (1 : ℝ) else 0) - (p ν : ℝ) * (p a : ℝ) / r)) = _
  calc
    _ = ∑ a : Fin 4,
        ((if μ = a then (1 : ℝ) else 0) * (if ν = a then 1 else 0) -
          (if μ = a then 1 else 0) * ((p ν : ℝ) * (p a : ℝ) / r) -
          ((p μ : ℝ) * (p a : ℝ) / r) * (if ν = a then 1 else 0) +
          ((p μ : ℝ) * (p ν : ℝ) / r ^ 2) * (p a : ℝ) ^ 2) := by
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = (if μ = ν then 1 else 0) - (p ν : ℝ) * (p μ : ℝ) / r -
        (p μ : ℝ) * (p ν : ℝ) / r + ((p μ : ℝ) * (p ν : ℝ) / r ^ 2) * r := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        hdd, hdq, hqd, ← Finset.mul_sum, hpsq]
    _ = _ := by
      change _ = (if μ = ν then 1 else 0) - (p μ : ℝ) * (p ν : ℝ) / r
      field_simp [hr]
      ring

theorem maxwell_transverse_scaled_gram (p : MaxwellMomentum) (μ ν : Fin 4) :
    (∑ a, (maxwellTransverseEntry p μ a / ‖maxwellMomentum p‖) *
      (maxwellTransverseEntry p ν a / ‖maxwellMomentum p‖)) =
      maxwellTransverseEntry p μ ν / ‖maxwellMomentum p‖ ^ 2 := by
  simp only [div_mul_div_comm, ← pow_two]
  rw [← Finset.sum_div, maxwell_transverse_entry_gram]

def maxwellGaussianCoefficient (p : MaxwellMomentum) (μ : Fin 4)
    (ω : MaxwellGaussianSample) : ℂ :=
  ∑ ν, ((maxwellTransverseEntry p μ ν / ‖maxwellMomentum p‖ : ℝ) : ℂ) *
    maxwellRealityGaussianCoefficient p ν ω

theorem maxwell_gaussian_seed_transverse_coordinates {L : ℝ} (hL : 0 < L) :
    ∀ᵐ ω ∂maxwellGaussianMeasure, ∀ p μ,
      maxwellTransverseCoefficientMap L p μ (maxwellGaussianSeed L ω) =
        maxwellGaussianCoefficient p μ ω := by
  filter_upwards [maxwell_gaussian_seed_reality_coordinates hL] with ω hω
  intro p μ
  simp only [maxwellTransverseCoefficientMap, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, hω, Complex.real_smul, maxwellGaussianCoefficient]

theorem maxwell_gaussian_coefficient_zero (μ : Fin 4) (ω : MaxwellGaussianSample) :
    maxwellGaussianCoefficient 0 μ ω = 0 := by
  simp [maxwellGaussianCoefficient, maxwellTransverseEntry]

theorem maxwell_gaussian_coefficient_pair_integrable (p q : MaxwellMomentum)
    (μ ν : Fin 4) : Integrable (fun ω => maxwellGaussianCoefficient p μ ω *
      maxwellGaussianCoefficient q ν ω) maxwellGaussianMeasure := by
  have he (ω : MaxwellGaussianSample) :
      maxwellGaussianCoefficient p μ ω * maxwellGaussianCoefficient q ν ω =
        ∑ a, ∑ b,
          (((maxwellTransverseEntry p μ a / ‖maxwellMomentum p‖ : ℝ) : ℂ) *
            ((maxwellTransverseEntry q ν b / ‖maxwellMomentum q‖ : ℝ) : ℂ)) *
          (maxwellRealityGaussianCoefficient p a ω * maxwellRealityGaussianCoefficient q b ω) := by
    simp only [maxwellGaussianCoefficient, Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [he]
  exact integrable_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ =>
    (maxwell_reality_gaussian_pair_integrable p q a b).const_mul _))

/-- The exact ordinary Maxwell Fourier covariance, with no smoothing
factor left over from the auxiliary Hilbert-space weight. -/
theorem maxwell_gaussian_coefficient_covariance (p q : MaxwellMomentum) (μ ν : Fin 4) :
    (∫ ω, maxwellGaussianCoefficient p μ ω * maxwellGaussianCoefficient q ν ω
      ∂maxwellGaussianMeasure) =
      if p = -q then
        ((maxwellTransverseEntry p μ ν / ‖maxwellMomentum p‖ ^ 2 : ℝ) : ℂ) else 0 := by
  classical
  let a (j : Fin 4) : ℂ := (maxwellTransverseEntry p μ j / ‖maxwellMomentum p‖ : ℝ)
  let b (j : Fin 4) : ℂ := (maxwellTransverseEntry q ν j / ‖maxwellMomentum q‖ : ℝ)
  let f (i j : Fin 4) (ω : MaxwellGaussianSample) :=
    (a i * b j) * (maxwellRealityGaussianCoefficient p i ω *
      maxwellRealityGaussianCoefficient q j ω)
  have hi (i j) : Integrable (f i j) maxwellGaussianMeasure :=
    (maxwell_reality_gaussian_pair_integrable p q i j).const_mul _
  have he (ω : MaxwellGaussianSample) :
      maxwellGaussianCoefficient p μ ω * maxwellGaussianCoefficient q ν ω =
        ∑ i, ∑ j, f i j ω := by
    simp only [maxwellGaussianCoefficient, Fintype.sum_mul_sum, f, a, b,
      mul_mul_mul_comm]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hi _ j)]
  have hf (i j) : (∫ ω, f i j ω ∂maxwellGaussianMeasure) =
      (a i * b j) * (if p = -q ∧ i = j then 1 else 0) := by
    rw [show (∫ ω, f i j ω ∂maxwellGaussianMeasure) =
      (a i * b j) * (∫ ω, maxwellRealityGaussianCoefficient p i ω *
        maxwellRealityGaussianCoefficient q j ω ∂maxwellGaussianMeasure)
      from integral_const_mul _ _, maxwell_reality_gaussian_covariance]
  simp only [hf]
  by_cases hpq : p = -q
  · have hq : q = -p := by rw [hpq, neg_neg]
    subst q
    simp only [neg_neg, true_and, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [a, b, maxwell_transverse_entry_neg, maxwell_momentum_neg, norm_neg]
    exact_mod_cast maxwell_transverse_scaled_gram p μ ν
  · simp [hpq]

theorem maxwell_transverse_coordinate_covariance {L : ℝ} (hL : 0 < L)
    (p q : MaxwellMomentum) (μ ν : Fin 4) :
    (∫ ω, maxwellTransverseCoefficientMap L p μ (maxwellGaussianSeed L ω) *
      maxwellTransverseCoefficientMap L q ν (maxwellGaussianSeed L ω)
        ∂maxwellGaussianMeasure) =
      if p = -q then
        ((maxwellTransverseEntry p μ ν / ‖maxwellMomentum p‖ ^ 2 : ℝ) : ℂ) else 0 := by
  refine (integral_congr_ae ?_).trans (maxwell_gaussian_coefficient_covariance p q μ ν)
  filter_upwards [maxwell_gaussian_seed_transverse_coordinates hL] with ω hω
  rw [hω p μ, hω q ν]

/-- Every finite real linear probe of the physical complex Fourier
coefficients has a centered real Gaussian law. Complex coefficients in
the probe include arbitrary real combinations of real and imaginary
parts, so this is finite-dimensional real Gaussianity. -/
theorem maxwell_gaussian_coefficient_finite_probe {K : Type*} [Fintype K]
    (p : K → MaxwellMomentum) (μ : K → Fin 4) (c : K → ℂ) :
    ∃ v : ℝ≥0, maxwellGaussianMeasure.map
      (fun ω => (∑ k, c k * maxwellGaussianCoefficient (p k) (μ k) ω).re) =
        gaussianReal 0 v := by
  let s (i : K × (Fin 4 × (Bool × Fin 2))) : MaxwellGaussianIndex :=
    maxwellRealityGaussianSlot (p i.1) i.2.1 i.2.2
  let a (i : K × (Fin 4 × (Bool × Fin 2))) : ℝ :=
    (c i.1 * ((maxwellTransverseEntry (p i.1) (μ i.1) i.2.1 /
      ‖maxwellMomentum (p i.1)‖ : ℝ) : ℂ) * maxwellRealityGaussianPhase i.2.2).re
  have he (ω : MaxwellGaussianSample) :
      (∑ k, c k * maxwellGaussianCoefficient (p k) (μ k) ω).re =
        ∑ i, a i * ω (s i) := by
    simp only [maxwellGaussianCoefficient, maxwellRealityGaussianCoefficient,
      Finset.mul_sum, Complex.re_sum, Fintype.sum_prod_type, a, s]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro t _
    rw [← mul_assoc, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  simpa only [he] using maxwell_gaussian_indexed_probe_law s a

theorem maxwell_transverse_coordinate_finite_probe {L : ℝ} (hL : 0 < L)
    {K : Type*} [Fintype K] (p : K → MaxwellMomentum) (μ : K → Fin 4) (c : K → ℂ) :
    ∃ v : ℝ≥0, maxwellGaussianMeasure.map (fun ω =>
      (∑ k, c k * maxwellTransverseCoefficientMap L (p k) (μ k)
        (maxwellGaussianSeed L ω)).re) = gaussianReal 0 v := by
  obtain ⟨v, hv⟩ := maxwell_gaussian_coefficient_finite_probe p μ c
  refine ⟨v, (Measure.map_congr ?_).trans hv⟩
  filter_upwards [maxwell_gaussian_seed_transverse_coordinates hL] with ω hω
  simp only [hω]

end UV.ExpandedFredholm
