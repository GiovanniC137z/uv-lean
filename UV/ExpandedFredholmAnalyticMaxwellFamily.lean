import UV.ExpandedFredholmAnalyticDiracDomain
import UV.ExpandedFredholmAnalyticGaussian
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The literal fixed-depth Fourier interaction on the reference four-torus.

The momentum indices, Poisson multipliers, spin matrices, and rank-one
vectors below are explicit. The coefficient Hilbert space records
exp(-L|p|/4) times the Fourier field. Thus its nuclear-family estimate is
proved from lattice summability rather than postulated. The subsequent
Maxwell law must still be identified with a Gaussian law on this space;
the construction here does not replace that probability-theoretic step.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace ENNReal ComplexConjugate

namespace UV.ExpandedFredholm

abbrev MaxwellMomentum := Fin 4 → ℤ
abbrev MaxwellSpinorSpace := DiracFourierSpace MaxwellMomentum
abbrev MaxwellCoefficientSpace := lp (fun _ : MaxwellMomentum × Fin 4 => ℂ) 2
abbrev MaxwellNuclearIndex := (Fin 4 × Fin 4) × (MaxwellMomentum × MaxwellMomentum)

def maxwellMomentum (k : MaxwellMomentum) : DiracMomentum :=
  WithLp.toLp 2 (fun j => (k j : ℝ))

theorem maxwell_momentum_add (k p : MaxwellMomentum) :
    maxwellMomentum (k + p) = maxwellMomentum k + maxwellMomentum p := by
  ext j
  simp [maxwellMomentum]

theorem maxwell_momentum_neg (k : MaxwellMomentum) :
    maxwellMomentum (-k) = -maxwellMomentum k := by
  ext j
  simp [maxwellMomentum]

def maxwellPoisson (L : ℝ) (k : MaxwellMomentum) : ℝ :=
  Real.exp (-L * ‖maxwellMomentum k‖)

theorem maxwell_poisson_pos (L : ℝ) (k : MaxwellMomentum) :
    0 < maxwellPoisson L k := Real.exp_pos _

theorem maxwell_poisson_neg (L : ℝ) (k : MaxwellMomentum) :
    maxwellPoisson L (-k) = maxwellPoisson L k := by
  simp [maxwellPoisson, maxwell_momentum_neg]

private theorem maxwell_integer_exponential {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * |(n : ℝ)|)) := by
  have hn : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ))) := by
    simpa only [mul_comm] using
      (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ha))
  simpa [summable_int_iff_summable_nat_and_neg] using And.intro hn hn

private theorem maxwell_count_pi :
    Measure.pi (fun _ : Fin 4 => (Measure.count : Measure ℤ)) =
      (Measure.count : Measure MaxwellMomentum) := by
  apply Measure.ext_of_singleton
  intro k
  rw [← Set.univ_pi_singleton k, Measure.pi_pi, Set.univ_pi_singleton]
  simp

private theorem maxwell_integer_product_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun k : MaxwellMomentum => ∏ j, Real.exp (-a * |(k j : ℝ)|)) := by
  have hi : Integrable (fun n : ℤ => Real.exp (-a * |(n : ℝ)|)) Measure.count :=
    integrable_count_iff.mpr (by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
        maxwell_integer_exponential ha)
  have hprod := Integrable.fintype_prod (ι := Fin 4) (fun _ => hi)
  rw [maxwell_count_pi] at hprod
  have hsum := integrable_count_iff.mp hprod
  simpa only [norm_prod, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hsum

/-- The actual four-dimensional Poisson sequence is summable at every
positive depth. No shell-count or summability premise is required. -/
theorem maxwell_poisson_summable {L : ℝ} (hL : 0 < L) :
    Summable (maxwellPoisson L) := by
  apply (maxwell_integer_product_summable (div_pos hL (by norm_num : (0 : ℝ) < 4))).of_nonneg_of_le
    (fun k => (maxwell_poisson_pos L k).le)
  intro k
  have hcoord (j : Fin 4) : |(k j : ℝ)| ≤ ‖maxwellMomentum k‖ := by
    simpa only [maxwellMomentum, PiLp.toLp_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (maxwellMomentum k) j
  have hsum : (∑ j, |(k j : ℝ)|) ≤ 4 * ‖maxwellMomentum k‖ := by
    calc
      _ ≤ ∑ _ : Fin 4, ‖maxwellMomentum k‖ := Finset.sum_le_sum (fun j _ => hcoord j)
      _ = _ := by simp
  unfold maxwellPoisson
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hsum hL.le]

/-- Splitting the two literal Poisson factors leaves exponential decay
in the photon momentum and in the incoming charged momentum. -/
theorem maxwell_poisson_pair_bound {L : ℝ} (hL : 0 ≤ L)
    (p k : MaxwellMomentum) :
    maxwellPoisson L (k + p) * maxwellPoisson L k ≤
      maxwellPoisson (L / 2) p * maxwellPoisson (L / 2) k := by
  have hp : ‖maxwellMomentum p‖ ≤
      ‖maxwellMomentum (k + p)‖ + ‖maxwellMomentum k‖ := by
    have h := norm_sub_le (maxwellMomentum (k + p)) (maxwellMomentum k)
    rw [maxwell_momentum_add, add_sub_cancel_left] at h
    simpa only [maxwell_momentum_add] using h
  simp only [maxwellPoisson, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hp hL,
    mul_nonneg hL (norm_nonneg (maxwellMomentum (k + p)))]

/-- A Fourier basis vector in the actual spinor Hilbert space. -/
def maxwellBasis (k : MaxwellMomentum) (a : Fin 4) : MaxwellSpinorSpace :=
  lp.single 2 k (EuclideanSpace.single a (1 : ℂ))

theorem maxwell_basis_norm (k : MaxwellMomentum) (a : Fin 4) :
    ‖maxwellBasis k a‖ = 1 := by
  simp [maxwellBasis, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

theorem maxwell_basis_inner (k : MaxwellMomentum) (a : Fin 4) (x : MaxwellSpinorSpace) :
    inner ℂ (maxwellBasis k a) x = x k a := by
  simp [maxwellBasis, lp.inner_single_left, EuclideanSpace.inner_single_left]

def maxwellGammaBasis (μ a : Fin 4) : DiracSpinor :=
  Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (euclideanGamma μ)
    (EuclideanSpace.single a (1 : ℂ))

/-- Recover the unsmoothed Fourier field from its weighted Hilbert
coordinate. This map is linear; the exponential factor here cancels a
quarter of the decay proved in `maxwell_poisson_pair_bound`. -/
def maxwellCoefficient (L : ℝ) (p : MaxwellMomentum) (μ : Fin 4)
    (x : MaxwellCoefficientSpace) : ℂ :=
  (Real.exp (L * ‖maxwellMomentum p‖ / 4) : ℂ) * x (p, μ)

def maxwellNuclearLeft (i : MaxwellNuclearIndex) : MaxwellSpinorSpace :=
  maxwellBasis i.2.2 i.1.2

def maxwellNuclearVector (L : ℝ) (i : MaxwellNuclearIndex)
    (x : MaxwellCoefficientSpace) : MaxwellSpinorSpace :=
  ((maxwellPoisson L (i.2.2 + i.2.1) * maxwellPoisson L i.2.2 : ℝ) : ℂ) •
    (maxwellCoefficient L i.2.1 i.1.1 x •
      lp.single 2 (i.2.2 + i.2.1) (maxwellGammaBasis i.1.1 i.1.2))

def maxwellNuclearMajorant (L : ℝ) (i : MaxwellNuclearIndex) : ℝ :=
  ‖maxwellGammaBasis i.1.1 i.1.2‖ *
    (maxwellPoisson (L / 4) i.2.1 * maxwellPoisson (L / 2) i.2.2)

theorem maxwell_nuclear_vector_bound {L : ℝ} (hL : 0 ≤ L)
    (i : MaxwellNuclearIndex) (x : MaxwellCoefficientSpace) :
    ‖maxwellNuclearVector L i x‖ ≤ maxwellNuclearMajorant L i * ‖x‖ := by
  have hx := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x (i.2.1, i.1.1)
  have hp := maxwell_poisson_pair_bound hL i.2.1 i.2.2
  have he : maxwellPoisson (L / 2) i.2.1 *
      Real.exp (L * ‖maxwellMomentum i.2.1‖ / 4) = maxwellPoisson (L / 4) i.2.1 := by
    unfold maxwellPoisson
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [maxwellNuclearVector, maxwellCoefficient, norm_smul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (maxwell_poisson_pos _ _), abs_of_pos (Real.exp_pos _), lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  calc
    _ ≤ (maxwellPoisson (L / 2) i.2.1 * maxwellPoisson (L / 2) i.2.2) *
        (Real.exp (L * ‖maxwellMomentum i.2.1‖ / 4) * ‖x‖ *
          ‖maxwellGammaBasis i.1.1 i.1.2‖) := by
      apply mul_le_mul hp
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx (Real.exp_nonneg _)) (norm_nonneg _)
      · positivity
      · exact mul_nonneg (maxwell_poisson_pos _ _).le (maxwell_poisson_pos _ _).le
    _ = maxwellNuclearMajorant L i * ‖x‖ := by
      unfold maxwellNuclearMajorant
      calc
        _ = ‖maxwellGammaBasis i.1.1 i.1.2‖ *
            ((maxwellPoisson (L / 2) i.2.1 * Real.exp (L * ‖maxwellMomentum i.2.1‖ / 4)) *
              maxwellPoisson (L / 2) i.2.2) * ‖x‖ := by ring
        _ = _ := by rw [he]

private def maxwellNuclearLinear (L : ℝ) (i : MaxwellNuclearIndex) :
    MaxwellCoefficientSpace →ₗ[ℂ] MaxwellSpinorSpace where
  toFun := maxwellNuclearVector L i
  map_add' x y := by
    simp [maxwellNuclearVector, maxwellCoefficient, mul_add, add_smul, smul_add]
  map_smul' c x := by
    simp only [maxwellNuclearVector, maxwellCoefficient, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm (Real.exp (L * ‖maxwellMomentum i.2.1‖ / 4) : ℂ) c, mul_smul]
    exact smul_comm _ _ _

def maxwellNuclearMap {L : ℝ} (hL : 0 < L) (i : MaxwellNuclearIndex) :
    MaxwellCoefficientSpace →L[ℝ] MaxwellSpinorSpace :=
  ((maxwellNuclearLinear L i).mkContinuous (maxwellNuclearMajorant L i)
    (maxwell_nuclear_vector_bound hL.le i)).restrictScalars ℝ

theorem maxwell_nuclear_map_apply {L : ℝ} (hL : 0 < L) (i : MaxwellNuclearIndex)
    (x : MaxwellCoefficientSpace) : maxwellNuclearMap hL i x = maxwellNuclearVector L i x := rfl

theorem maxwell_nuclear_majorant_summable {L : ℝ} (hL : 0 < L) :
    Summable (maxwellNuclearMajorant L) := by
  have hp := (maxwell_poisson_summable (div_pos hL (by norm_num : (0 : ℝ) < 4))).mul_of_nonneg
    (maxwell_poisson_summable (div_pos hL (by norm_num : (0 : ℝ) < 2)))
    (fun _ => (maxwell_poisson_pos _ _).le) (fun _ => (maxwell_poisson_pos _ _).le)
  exact (Summable.of_finite (f := fun j : Fin 4 × Fin 4 => ‖maxwellGammaBasis j.1 j.2‖)).mul_of_nonneg
    hp (fun _ => norm_nonneg _)
      (fun _ => mul_nonneg (maxwell_poisson_pos _ _).le (maxwell_poisson_pos _ _).le)

/-- The coefficient-to-rank-one maps have summable operator norms for
every fixed positive depth. In particular, the entire determinant and
Gaussian averaging theorems apply to this explicit Fourier family. -/
theorem maxwell_nuclear_map_summable {L : ℝ} (hL : 0 < L) :
    Summable (fun i => ‖maxwellNuclearLeft i‖ * ‖maxwellNuclearMap hL i‖) := by
  apply (maxwell_nuclear_majorant_summable hL).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i
  rw [maxwellNuclearLeft, maxwell_basis_norm, one_mul]
  exact (maxwellNuclearMap hL i).opNorm_le_bound
    (mul_nonneg (norm_nonneg _)
      (mul_nonneg (maxwell_poisson_pos _ _).le (maxwell_poisson_pos _ _).le))
    (maxwell_nuclear_vector_bound hL.le i)

theorem maxwell_nuclear_family_summable {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) :
    Summable (fun i => ‖maxwellNuclearLeft i‖ * ‖maxwellNuclearVector L i x‖) :=
  linear_nuclear_summable maxwellNuclearLeft (maxwellNuclearMap hL)
    (maxwell_nuclear_map_summable hL) x

/-- The actual norm-summed Fourier interaction; each individual summand
has the incoming/outgoing Poisson vertex coefficient of the source. -/
def maxwellFourierInteraction (L : ℝ) (x : MaxwellCoefficientSpace) :
    MaxwellSpinorSpace →L[ℂ] MaxwellSpinorSpace :=
  nuclearOperator maxwellNuclearLeft (fun i => maxwellNuclearVector L i x)

theorem maxwell_fourier_rank_one_apply (L : ℝ) (i : MaxwellNuclearIndex)
    (x : MaxwellCoefficientSpace) (ψ : MaxwellSpinorSpace) :
    nuclearRankOne (maxwellNuclearLeft i) (maxwellNuclearVector L i x) ψ =
      ψ i.2.2 i.1.2 • maxwellNuclearVector L i x := by
  rw [nuclear_rank_one_apply]
  rw [maxwellNuclearLeft, maxwell_basis_inner]

theorem maxwell_fourier_determinant_continuous {L : ℝ} (hL : 0 < L) :
    Continuous (fun p : MaxwellCoefficientSpace × ℂ =>
      SectorPlane.schurNuclearDet maxwellNuclearLeft
        (fun i => p.2 • maxwellNuclearVector L i p.1)) :=
  linear_nuclear_det_continuous maxwellNuclearLeft (maxwellNuclearMap hL)
    (maxwell_nuclear_map_summable hL)

section TransverseMaxwellCoefficients

private def maxwellCoefficientLinear (L : ℝ) (p : MaxwellMomentum) (μ : Fin 4) :
    MaxwellCoefficientSpace →ₗ[ℂ] ℂ where
  toFun := maxwellCoefficient L p μ
  map_add' x y := by simp [maxwellCoefficient, mul_add]
  map_smul' c x := by simp [maxwellCoefficient, mul_left_comm]

/-- A genuine bounded real-linear Fourier coordinate map on the weighted
coefficient space, before transverse projection and the reality pairing. -/
def maxwellCoefficientMap (L : ℝ) (p : MaxwellMomentum) (μ : Fin 4) :
    MaxwellCoefficientSpace →L[ℝ] ℂ :=
  ((maxwellCoefficientLinear L p μ).mkContinuous
    (Real.exp (L * ‖maxwellMomentum p‖ / 4)) (fun x => by
      simp only [maxwellCoefficientLinear, maxwellCoefficient, LinearMap.coe_mk,
        AddHom.coe_mk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x (p, μ))
        (Real.exp_nonneg _))).restrictScalars ℝ

theorem maxwell_coefficient_map_apply (L : ℝ) (p : MaxwellMomentum) (μ : Fin 4)
    (x : MaxwellCoefficientSpace) :
    maxwellCoefficientMap L p μ x = maxwellCoefficient L p μ x := rfl

/-- Pairing opposite Fourier modes enforces the real-field constraint.
The two independent real components of the seed each have unit variance;
the factor one half gives the ordinary complex Fourier normalization. -/
def maxwellRealityCoefficientMap (L : ℝ) (p : MaxwellMomentum) (μ : Fin 4) :
    MaxwellCoefficientSpace →L[ℝ] ℂ :=
  (1 / 2 : ℝ) • (maxwellCoefficientMap L p μ +
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (maxwellCoefficientMap L (-p) μ))

theorem maxwell_reality_coefficient_apply (L : ℝ) (p : MaxwellMomentum) (μ : Fin 4)
    (x : MaxwellCoefficientSpace) :
    maxwellRealityCoefficientMap L p μ x =
      (maxwellCoefficient L p μ x + conj (maxwellCoefficient L (-p) μ x)) / 2 := by
  simp [maxwellRealityCoefficientMap, maxwell_coefficient_map_apply,
    Complex.real_smul, div_eq_mul_inv, mul_comm]
  ring

theorem maxwell_reality_coefficient_neg (L : ℝ) (p : MaxwellMomentum) (μ : Fin 4)
    (x : MaxwellCoefficientSpace) :
    maxwellRealityCoefficientMap L (-p) μ x =
      conj (maxwellRealityCoefficientMap L p μ x) := by
  simp [maxwell_reality_coefficient_apply, map_add, Complex.conj_ofNat, add_comm]

/-- The actual transverse Maxwell projector on the reference four-torus.
Its zero mode is fixed to zero, as in the source statement. -/
def maxwellTransverseEntry (p : MaxwellMomentum) (μ ν : Fin 4) : ℝ :=
  if p = 0 then 0 else
    (if μ = ν then 1 else 0) -
      (p μ : ℝ) * (p ν : ℝ) / ‖maxwellMomentum p‖ ^ 2

theorem maxwell_transverse_entry_neg (p : MaxwellMomentum) (μ ν : Fin 4) :
    maxwellTransverseEntry (-p) μ ν = maxwellTransverseEntry p μ ν := by
  simp [maxwellTransverseEntry, maxwell_momentum_neg]

/-- The literal Maxwell coefficient is Π(p)/|p| applied to the real-field
Fourier seed. Every map here is explicitly real-linear. -/
def maxwellTransverseCoefficientMap (L : ℝ) (p : MaxwellMomentum) (μ : Fin 4) :
    MaxwellCoefficientSpace →L[ℝ] ℂ :=
  ∑ ν, (maxwellTransverseEntry p μ ν / ‖maxwellMomentum p‖) •
    maxwellRealityCoefficientMap L p ν

theorem maxwell_transverse_coefficient_zero (L : ℝ) (μ : Fin 4)
    (x : MaxwellCoefficientSpace) : maxwellTransverseCoefficientMap L 0 μ x = 0 := by
  simp [maxwellTransverseCoefficientMap, maxwellTransverseEntry]

theorem maxwell_transverse_coefficient_neg (L : ℝ) (p : MaxwellMomentum) (μ : Fin 4)
    (x : MaxwellCoefficientSpace) :
    maxwellTransverseCoefficientMap L (-p) μ x =
      conj (maxwellTransverseCoefficientMap L p μ x) := by
  simp [maxwellTransverseCoefficientMap, maxwell_transverse_entry_neg,
    maxwell_momentum_neg, maxwell_reality_coefficient_neg, Complex.real_smul]

end TransverseMaxwellCoefficients

section ActualGaussianSeed

abbrev MaxwellGaussianIndex := (MaxwellMomentum × Fin 4) × Fin 2
abbrev MaxwellGaussianSample := MaxwellGaussianIndex → ℝ

/-- The actual countable product of standard real Gaussian coordinates.
The transverse and opposite-mode maps above produce the physical
zero-mode-fixed real Maxwell Fourier field from these coordinates. -/
def maxwellGaussianMeasure : Measure MaxwellGaussianSample :=
  Measure.infinitePi (fun _ : MaxwellGaussianIndex => gaussianReal 0 1)

instance maxwellGaussianMeasure_probability : IsProbabilityMeasure maxwellGaussianMeasure := by
  unfold maxwellGaussianMeasure
  infer_instance

theorem maxwell_gaussian_coordinate_law (j : MaxwellGaussianIndex) :
    maxwellGaussianMeasure.map (fun ω => ω j) = gaussianReal 0 1 :=
  (measurePreserving_eval_infinitePi
    (fun _ : MaxwellGaussianIndex => gaussianReal 0 1) j).map_eq

/-- Every actual scalar coordinate has all absolute exponential moments.
No independence between the paired p and -p field modes is assumed. -/
theorem maxwell_gaussian_coordinate_exponential (j : MaxwellGaussianIndex) (t : ℝ) :
    Integrable (fun ω : MaxwellGaussianSample => Real.exp (t * |ω j|))
      maxwellGaussianMeasure := by
  simpa only [Function.comp_def, Real.norm_eq_abs] using
    (measurePreserving_eval_infinitePi
      (fun _ : MaxwellGaussianIndex => gaussianReal 0 1) j).integrable_comp_of_integrable
      (gaussian_integrable_exp_norm (gaussianReal 0 1) t)

/-- The weighted Hilbert-space seed is an explicit series of Fourier
coordinate vectors. Its almost-sure convergence and exponential norm
moments are the next measure-theoretic obligations, rather than hypotheses
hidden inside this definition. -/
def maxwellGaussianSeedTerm (L : ℝ) (j : MaxwellGaussianIndex)
    (ω : MaxwellGaussianSample) : MaxwellCoefficientSpace :=
  lp.single 2 j.1
    ((maxwellPoisson (L / 4) j.1.1 : ℂ) *
      (if j.2 = 0 then (ω j : ℂ) else Complex.I * (ω j : ℂ)))

def maxwellGaussianSeed (L : ℝ) (ω : MaxwellGaussianSample) : MaxwellCoefficientSpace :=
  ∑' j, maxwellGaussianSeedTerm L j ω

end ActualGaussianSeed

section WeightedMarginalJensen

/-- The finite weighted-marginal estimate used in the source proof.
There is no independence premise. Unused weight is placed at zero. -/
theorem weighted_exponential_finite_bound {J : Type*} (a y : J → ℝ)
    (s : Finset J) {A : ℝ} (hA : 0 < A) (ha : ∀ j, 0 ≤ a j)
    (hs : ∑ j ∈ s, a j ≤ A) (t : ℝ) :
    Real.exp (t * ∑ j ∈ s, a j * y j) ≤
      1 + A⁻¹ * ∑ j ∈ s, a j * Real.exp (t * A * y j) := by
  have hw : (∑ j ∈ s, a j / A) ≤ 1 := by
    rw [← Finset.sum_div]
    exact (div_le_one hA).mpr hs
  have hw0 : 0 ≤ ∑ j ∈ s, a j / A :=
    Finset.sum_nonneg (fun j _ => div_nonneg (ha j) hA.le)
  have hj := convexOn_exp.map_add_sum_le
    (t := s) (w := fun j => a j / A) (p := fun j => t * A * y j)
    (v := 1 - ∑ j ∈ s, a j / A) (q := 0)
    (fun j _ => div_nonneg (ha j) hA.le) (by ring)
    (fun _ _ => Set.mem_univ _) (sub_nonneg.mpr hw) (Set.mem_univ _)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hj
  have hl : (∑ j ∈ s, (a j / A) * (t * A * y j)) =
      t * ∑ j ∈ s, a j * y j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hA.ne']
  have hr : (∑ j ∈ s, (a j / A) * Real.exp (t * A * y j)) =
      A⁻¹ * ∑ j ∈ s, a j * Real.exp (t * A * y j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hl, hr] at hj
  linarith

/-- Passage to the actual countable sum in the same weighted estimate.
The summability assumptions here are scalar series properties that can
be proved from the common Gaussian marginal by Tonelli; no joint
Gaussianity or independence is needed by Jensen's inequality. -/
theorem weighted_exponential_tsum_bound {J : Type*} (a y : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    (hA : 0 < ∑' j, a j) (t : ℝ)
    (hy : Summable (fun j => a j * y j))
    (he : Summable (fun j => a j * Real.exp (t * (∑' k, a k) * y j))) :
    Real.exp (t * ∑' j, a j * y j) ≤
      1 + (∑' j, a j)⁻¹ * ∑' j, a j * Real.exp (t * (∑' k, a k) * y j) := by
  have ht : Tendsto (fun s : Finset J => Real.exp (t * ∑ j ∈ s, a j * y j))
      atTop (𝓝 (Real.exp (t * ∑' j, a j * y j))) :=
    (hy.hasSum.const_mul t).rexp
  apply le_of_tendsto ht
  filter_upwards with s
  exact (weighted_exponential_finite_bound a y s hA ha
    (hs.sum_le_tsum s (fun j _ => ha j)) t).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left
      (he.sum_le_tsum s (fun j _ => mul_nonneg (ha j) (Real.exp_nonneg _)))
      (inv_nonneg.mpr hA.le)) 1)

end WeightedMarginalJensen

section ActualGaussianWeightedMoments

/-- Tonelli gives both almost-sure scalar summability and an integrable
sum from summable nonnegative marginal integrals. -/
theorem nonnegative_series_integrable_and_ae_summable
    {J Ω : Type*} [Countable J] [MeasurableSpace Ω] (μ : Measure Ω)
    (F : J → Ω → ℝ) (hF0 : ∀ j ω, 0 ≤ F j ω)
    (hFm : ∀ j, Measurable (F j)) (hFi : ∀ j, Integrable (F j) μ)
    (hFs : Summable (fun j => ∫ ω, F j ω ∂μ)) :
    Integrable (fun ω => ∑' j, F j ω) μ ∧
      ∀ᵐ ω ∂μ, Summable (fun j => F j ω) := by
  let G : Ω → ℝ≥0∞ := fun ω => ∑' j, ENNReal.ofReal (F j ω)
  have hGm : Measurable G :=
    Measurable.ennreal_tsum (fun j => (hFm j).ennreal_ofReal)
  have hrow (j : J) : ∫⁻ ω, ENNReal.ofReal (F j ω) ∂μ =
      ENNReal.ofReal (∫ ω, F j ω ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hFi j)
      (Eventually.of_forall (hF0 j))).symm
  have hGf : ∫⁻ ω, G ω ∂μ ≠ ⊤ := by
    unfold G
    rw [lintegral_tsum (fun j => (hFm j).ennreal_ofReal.aemeasurable)]
    simp_rw [hrow]
    exact hFs.tsum_ofReal_ne_top
  have hGeq (ω : Ω) : (G ω).toReal = ∑' j, F j ω := by
    simp only [G, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (hF0 _ _)]
  refine ⟨?_, ?_⟩
  · simpa only [hGeq] using integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hGf
  · filter_upwards [ae_lt_top' hGm.aemeasurable hGf] with ω hω
    have h := ENNReal.summable_toReal hω.ne
    simpa only [G, ENNReal.toReal_ofReal (hF0 _ _)] using h

theorem maxwell_gaussian_coordinate_integral (j : MaxwellGaussianIndex)
    (f : ℝ → ℝ) (hf : StronglyMeasurable f) :
    (∫ ω : MaxwellGaussianSample, f (ω j) ∂maxwellGaussianMeasure) =
      ∫ x, f x ∂gaussianReal 0 1 := by
  rw [← maxwell_gaussian_coordinate_law j]
  exact (integral_map_of_stronglyMeasurable (measurable_pi_apply j) hf).symm

/-- A common nonnegative Gaussian marginal transfers to a weighted
countable sum. The sum is integrable and finite almost surely. -/
theorem maxwell_gaussian_weighted_sum (a : MaxwellGaussianIndex → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (f : ℝ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfm : Measurable f)
    (hfi : Integrable f (gaussianReal 0 1)) :
    Integrable (fun ω : MaxwellGaussianSample => ∑' j, a j * f (ω j))
      maxwellGaussianMeasure ∧
      ∀ᵐ ω ∂maxwellGaussianMeasure, Summable (fun j => a j * f (ω j)) := by
  apply nonnegative_series_integrable_and_ae_summable maxwellGaussianMeasure
    (fun j ω => a j * f (ω j))
    (fun j ω => mul_nonneg (ha j) (hf0 _))
    (fun j => measurable_const.mul (hfm.comp (measurable_pi_apply j)))
  · intro j
    exact ((measurePreserving_eval_infinitePi
      (fun _ : MaxwellGaussianIndex => gaussianReal 0 1) j).integrable_comp_of_integrable hfi).const_mul _
  · have he (j : MaxwellGaussianIndex) :
        (∫ ω : MaxwellGaussianSample, a j * f (ω j) ∂maxwellGaussianMeasure) =
          a j * ∫ x, f x ∂gaussianReal 0 1 := by
      rw [integral_const_mul, maxwell_gaussian_coordinate_integral j f hfm.stronglyMeasurable]
    simpa only [he] using hs.mul_right (∫ x, f x ∂gaussianReal 0 1)

/-- The precise countable weighted-marginal exponential estimate used
for Maxwell domination: every real parameter is allowed and no
independence assumption on opposite physical Fourier modes is needed. -/
theorem maxwell_gaussian_weighted_absolute_exponential
    (a : MaxwellGaussianIndex → ℝ) (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (t : ℝ) :
    Integrable (fun ω : MaxwellGaussianSample =>
      Real.exp (t * ∑' j, a j * |ω j|)) maxwellGaussianMeasure := by
  have hnorm : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
    simpa only [ContinuousLinearMap.id_apply, Real.norm_eq_abs] using
      (IsGaussian.integrable_dual (gaussianReal 0 1) (ContinuousLinearMap.id ℝ ℝ)).norm
  obtain ⟨hY, hYa⟩ := maxwell_gaussian_weighted_sum a ha hs
    (fun x : ℝ => |x|) abs_nonneg measurable_abs hnorm
  by_cases hzero : (∑' j, a j) = 0
  · have hz (j : MaxwellGaussianIndex) : a j = 0 := by
      apply le_antisymm _ (ha j)
      simpa only [hzero] using hs.le_tsum j (fun k _ => ha k)
    simpa only [hz, zero_mul, tsum_zero, mul_zero, Real.exp_zero] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : MaxwellGaussianSample => (1 : ℝ))
        maxwellGaussianMeasure)
  have hA : 0 < ∑' j, a j := lt_of_le_of_ne (tsum_nonneg ha) (Ne.symm hzero)
  have hEint : Integrable (fun x : ℝ => Real.exp ((t * (∑' j, a j)) * |x|))
      (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs] using
      gaussian_integrable_exp_norm (gaussianReal 0 1) (t * (∑' j, a j))
  obtain ⟨hE, hEa⟩ := maxwell_gaussian_weighted_sum a ha hs
    (fun x : ℝ => Real.exp ((t * (∑' j, a j)) * |x|))
    (fun _ => Real.exp_nonneg _) (by fun_prop) hEint
  apply ((integrable_const (1 : ℝ)).add (hE.const_mul ((∑' j, a j)⁻¹))).mono'
  · exact Real.continuous_exp.comp_aestronglyMeasurable
      (hY.const_mul t).aestronglyMeasurable
  · filter_upwards [hYa, hEa] with ω hy he
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact weighted_exponential_tsum_bound a (fun j => |ω j|) ha hs hA t hy he

end ActualGaussianWeightedMoments

section GaussianSeedConvergence

def maxwellGaussianWeight (L : ℝ) (j : MaxwellGaussianIndex) : ℝ :=
  maxwellPoisson (L / 4) j.1.1

theorem maxwell_gaussian_weight_summable {L : ℝ} (hL : 0 < L) :
    Summable (maxwellGaussianWeight L) := by
  have h1 := (maxwell_poisson_summable (div_pos hL (by norm_num : (0 : ℝ) < 4))).mul_of_nonneg
    (Summable.of_finite (f := fun _ : Fin 4 => (1 : ℝ)))
    (fun _ => (maxwell_poisson_pos _ _).le) (fun _ => zero_le_one)
  have h2 := h1.mul_of_nonneg (Summable.of_finite (f := fun _ : Fin 2 => (1 : ℝ)))
    (fun _ => mul_nonneg (maxwell_poisson_pos _ _).le zero_le_one) (fun _ => zero_le_one)
  simpa only [maxwellGaussianWeight, mul_one] using h2

theorem maxwell_gaussian_seed_term_norm (L : ℝ) (j : MaxwellGaussianIndex)
    (ω : MaxwellGaussianSample) :
    ‖maxwellGaussianSeedTerm L j ω‖ = maxwellGaussianWeight L j * |ω j| := by
  by_cases hj : j.2 = 0 <;>
    simp [maxwellGaussianSeedTerm, maxwellGaussianWeight, hj,
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
      abs_of_pos (maxwell_poisson_pos _ _)]

theorem maxwell_gaussian_seed_term_continuous (L : ℝ) (j : MaxwellGaussianIndex) :
    Continuous (maxwellGaussianSeedTerm L j) := by
  have hc : Continuous (fun ω : MaxwellGaussianSample =>
      (maxwellPoisson (L / 4) j.1.1 : ℂ) *
        (if j.2 = 0 then (ω j : ℂ) else Complex.I * (ω j : ℂ))) := by
    by_cases hj : j.2 = 0 <;> simp only [hj, if_true, if_false] <;> fun_prop
  exact (lp.isometry_single (p := 2) (E := fun _ : MaxwellMomentum × Fin 4 => ℂ)
    j.1).continuous.comp hc

theorem maxwell_gaussian_seed_ae_summable {L : ℝ} (hL : 0 < L) :
    ∀ᵐ ω ∂maxwellGaussianMeasure,
      Summable (fun j => ‖maxwellGaussianSeedTerm L j ω‖) := by
  have hnorm : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
    simpa only [ContinuousLinearMap.id_apply, Real.norm_eq_abs] using
      (IsGaussian.integrable_dual (gaussianReal 0 1) (ContinuousLinearMap.id ℝ ℝ)).norm
  have h := (maxwell_gaussian_weighted_sum (maxwellGaussianWeight L)
    (fun j => (maxwell_poisson_pos _ _).le) (maxwell_gaussian_weight_summable hL)
    (fun x : ℝ => |x|) abs_nonneg measurable_abs hnorm).2
  simpa only [maxwell_gaussian_seed_term_norm] using h

/-- The actual Gaussian seed series converges almost surely in the
Fourier coefficient Hilbert space, and its norm is dominated by the
countable weighted absolute-marginal sum. -/
theorem maxwell_gaussian_seed_ae_norm_bound {L : ℝ} (hL : 0 < L) :
    ∀ᵐ ω ∂maxwellGaussianMeasure,
      ‖maxwellGaussianSeed L ω‖ ≤ ∑' j, maxwellGaussianWeight L j * |ω j| := by
  filter_upwards [maxwell_gaussian_seed_ae_summable hL] with ω hω
  simpa only [maxwellGaussianSeed, maxwell_gaussian_seed_term_norm] using
    norm_tsum_le_tsum_norm hω

theorem maxwell_gaussian_seed_aestronglyMeasurable {L : ℝ} (hL : 0 < L) :
    AEStronglyMeasurable (maxwellGaussianSeed L) maxwellGaussianMeasure := by
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset MaxwellGaussianIndex))
    (f := fun s ω => ∑ j ∈ s, maxwellGaussianSeedTerm L j ω)
  · intro s
    exact s.aestronglyMeasurable_fun_sum
      (fun j _ => (maxwell_gaussian_seed_term_continuous L j).stronglyMeasurable.aestronglyMeasurable)
  · filter_upwards [maxwell_gaussian_seed_ae_summable hL] with ω hω
    exact hω.of_norm.hasSum

/-- Every linear exponential norm moment of the explicit Maxwell
Gaussian seed is finite. The proof uses the actual common marginals and
Jensen's inequality, so it does not assume a Banach Gaussian law. -/
theorem maxwell_gaussian_seed_exponential_norm {L : ℝ} (hL : 0 < L) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * ‖maxwellGaussianSeed L ω‖))
      maxwellGaussianMeasure := by
  apply (maxwell_gaussian_weighted_absolute_exponential (maxwellGaussianWeight L)
    (fun j => (maxwell_poisson_pos _ _).le) (maxwell_gaussian_weight_summable hL) |t|).mono'
  · exact Real.continuous_exp.comp_aestronglyMeasurable
      ((maxwell_gaussian_seed_aestronglyMeasurable hL).norm.const_mul t)
  · filter_upwards [maxwell_gaussian_seed_ae_norm_bound hL] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hω (abs_nonneg t))

end GaussianSeedConvergence

end UV.ExpandedFredholm
