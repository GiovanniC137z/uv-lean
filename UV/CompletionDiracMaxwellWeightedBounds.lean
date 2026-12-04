import UV.CompletionDiracMaxwellGraphBounds
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Lean.Util.CollectAxioms

/-! Quantitative statements for the actual Maxwell graph factors.

The zero-mode-fixed transverse covariance is the literal matrix
`Π(p) / |p|²`. Its operator norm is at most one at every nonzero
integer momentum. The proof uses the actual component Gram identity,
not an assumed projector or covariance norm.

Inserting `(1 + |q|)^s`, for a real `s ≥ 0`, on a charged line changes
the inverse-depth power from three to `3 + s`. The common-depth
corollary asks only for that inverse moment near zero and a finite
depth law; it adds no moment condition at large positive depth.

The literal shifted charged-line sum in the source's trace-norm
argument has the sharper bound `C_m (1 + L⁻³) exp (-L |p| / 2)`.
Its constant depends only on the mass, uniformly in the depth and
photon momentum. This follows from the existing sharp charged-line
sum at depth `L / 4` and the actual two-Poisson-factor inequality.
-/

noncomputable section
open MeasureTheory Matrix Real Set Filter
open UV.ChargedDirichlet UV.FurtherCurvatureLine
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped Topology Matrix.Norms.L2Operator ENNReal ComplexConjugate

namespace UV.ExpandedFredholm

def maxwellTransverseMatrix (p : MaxwellMomentum) : DiracMatrix :=
  fun μ ν => (maxwellTransverseEntry p μ ν : ℂ)

def maxwellPhotonCovarianceMatrix (p : MaxwellMomentum) : DiracMatrix :=
  (((‖maxwellMomentum p‖ ^ 2 : ℝ) : ℂ)⁻¹) • maxwellTransverseMatrix p

theorem maxwell_transverse_entry_symmetric (p : MaxwellMomentum) (μ ν : Fin 4) :
    maxwellTransverseEntry p μ ν = maxwellTransverseEntry p ν μ := by
  simp only [maxwellTransverseEntry, eq_comm, mul_comm]

theorem maxwell_transverse_matrix_adjoint (p : MaxwellMomentum) :
    (maxwellTransverseMatrix p)ᴴ = maxwellTransverseMatrix p := by
  ext μ ν
  change conj (maxwellTransverseEntry p ν μ : ℂ) =
    (maxwellTransverseEntry p μ ν : ℂ)
  rw [Complex.conj_ofReal, maxwell_transverse_entry_symmetric p ν μ]

theorem maxwell_transverse_matrix_square (p : MaxwellMomentum) :
    maxwellTransverseMatrix p * maxwellTransverseMatrix p = maxwellTransverseMatrix p := by
  ext μ ν
  simp only [Matrix.mul_apply, maxwellTransverseMatrix]
  have h : (∑ a : Fin 4, maxwellTransverseEntry p μ a * maxwellTransverseEntry p a ν) =
      maxwellTransverseEntry p μ ν := by
    calc
      _ = ∑ a : Fin 4, maxwellTransverseEntry p μ a * maxwellTransverseEntry p ν a := by
        apply Finset.sum_congr rfl
        intro a _
        rw [maxwell_transverse_entry_symmetric p a ν]
      _ = _ := maxwell_transverse_entry_gram p μ ν
  exact_mod_cast h

theorem maxwell_transverse_matrix_norm_le (p : MaxwellMomentum) :
    ‖maxwellTransverseMatrix p‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (maxwellTransverseMatrix p)
  rw [maxwell_transverse_matrix_adjoint, maxwell_transverse_matrix_square] at h
  nlinarith [norm_nonneg (maxwellTransverseMatrix p)]

/-- This matrix is precisely the opposite-mode covariance already
derived from the ordinary independent real Gaussian coordinates. -/
theorem maxwell_photon_covariance_matrix_apply (p : MaxwellMomentum) (μ ν : Fin 4) :
    maxwellPhotonCovarianceMatrix p μ ν = maxwellWickCovariance p (-p) μ ν := by
  simp only [maxwellPhotonCovarianceMatrix, Matrix.smul_apply, smul_eq_mul,
    maxwellTransverseMatrix, maxwellWickCovariance, neg_neg, eq_self, if_true,
    div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
  ring

theorem maxwell_photon_covariance_norm_le_inverse_square (p : MaxwellMomentum) :
    ‖maxwellPhotonCovarianceMatrix p‖ ≤ (‖maxwellMomentum p‖ ^ 2)⁻¹ := by
  rw [maxwellPhotonCovarianceMatrix, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (maxwell_transverse_matrix_norm_le p)
    (inv_nonneg.mpr (sq_nonneg _))).trans_eq (mul_one _)

/-- The source's unit Maxwell-line bound, with its actual Euclidean
operator norm and the integer nonzero-momentum gap. -/
theorem maxwell_photon_covariance_norm_le_one {p : MaxwellMomentum} (hp : p ≠ 0) :
    ‖maxwellPhotonCovarianceMatrix p‖ ≤ 1 := by
  have hg := maxwell_nonzero_momentum_gap hp
  have hsq : 1 ≤ ‖maxwellMomentum p‖ ^ 2 := by nlinarith
  exact (maxwell_photon_covariance_norm_le_inverse_square p).trans
    (inv_le_one_of_one_le₀ hsq)

/-- Pointwise comparison for the literal shifted sum in the source's
trace-norm estimate. The remaining charged-line depth is `L / 4`. -/
theorem maxwell_shifted_charged_line_bound (m L : ℝ) (hL : 0 ≤ L)
    (p k : MaxwellMomentum) :
    Real.exp (-L * (‖maxwellMomentum k‖ + ‖maxwellMomentum (k - p)‖)) /
        Real.sqrt (m ^ 2 + ‖maxwellMomentum k‖ ^ 2) ≤
      Real.exp (-L * ‖maxwellMomentum p‖ / 2) * lineWeight m (L / 4) k := by
  have hpair := maxwell_poisson_pair_bound hL (-p) k
  have hexp :
      Real.exp (-L * (‖maxwellMomentum k‖ + ‖maxwellMomentum (k - p)‖)) =
        maxwellPoisson L (k - p) * maxwellPoisson L k := by
    unfold maxwellPoisson
    rw [← Real.exp_add]
    congr 1
    ring
  have hdepth : maxwellPoisson (L / 2) p =
      Real.exp (-L * ‖maxwellMomentum p‖ / 2) := by
    unfold maxwellPoisson
    congr 1
    ring
  have hline : maxwellPoisson (L / 2) k /
      Real.sqrt (m ^ 2 + ‖maxwellMomentum k‖ ^ 2) =
        lineWeight m (L / 4) k := by
    have hscale : -(L / 2) * ‖maxwellMomentum k‖ =
        -2 * (L / 4) * ‖maxwellMomentum k‖ := by ring
    simp only [lineWeight, ← maxwell_momentum_lattice_length, maxwellPoisson, hscale]
  calc
    _ = (maxwellPoisson L (k - p) * maxwellPoisson L k) /
        Real.sqrt (m ^ 2 + ‖maxwellMomentum k‖ ^ 2) := by rw [hexp]
    _ ≤ (maxwellPoisson (L / 2) p * maxwellPoisson (L / 2) k) /
        Real.sqrt (m ^ 2 + ‖maxwellMomentum k‖ ^ 2) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      simpa only [sub_eq_add_neg, maxwell_poisson_neg] using hpair
    _ = _ := by rw [mul_div_assoc, hdepth, hline]

/-- The source's literal sharp shifted-sum estimate. The witness is
`64` times the existing one-line constant, so it depends only on `m`,
not on `L` or `p`. It holds for every photon momentum, including zero. -/
theorem maxwell_shifted_charged_line_sum {m : ℝ} (hm : 0 < m) :
    ∃ C > 0, ∀ L > 0, ∀ p : MaxwellMomentum,
      Summable (fun k : MaxwellMomentum =>
        Real.exp (-L * (‖maxwellMomentum k‖ + ‖maxwellMomentum (k - p)‖)) /
          Real.sqrt (m ^ 2 + ‖maxwellMomentum k‖ ^ 2)) ∧
      (∑' k : MaxwellMomentum,
        Real.exp (-L * (‖maxwellMomentum k‖ + ‖maxwellMomentum (k - p)‖)) /
          Real.sqrt (m ^ 2 + ‖maxwellMomentum k‖ ^ 2)) ≤
        C * (1 + (L⁻¹) ^ 3) * Real.exp (-L * ‖maxwellMomentum p‖ / 2) := by
  obtain ⟨C, hC, hsum⟩ := dirac_line_sum hm
  refine ⟨64 * C, by positivity, ?_⟩
  intro L hL p
  obtain ⟨hs, hbound⟩ := hsum (L / 4) (by positivity)
  let f : MaxwellMomentum → ℝ := fun k =>
    Real.exp (-L * (‖maxwellMomentum k‖ + ‖maxwellMomentum (k - p)‖)) /
      Real.sqrt (m ^ 2 + ‖maxwellMomentum k‖ ^ 2)
  let E : ℝ := Real.exp (-L * ‖maxwellMomentum p‖ / 2)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hmajor := hs.hasSum.mul_left E
  have hpoint (k : MaxwellMomentum) : f k ≤ E * lineWeight m (L / 4) k :=
    maxwell_shifted_charged_line_bound m L hL.le p k
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun k => by dsimp [f]; positivity) hpoint hmajor.summable
  refine ⟨hf, ?_⟩
  have hpower : ((L / 4)⁻¹) ^ 3 = 64 * (L⁻¹) ^ 3 := by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
    ring
  have hscale : C * (1 + ((L / 4)⁻¹) ^ 3) ≤
      (64 * C) * (1 + (L⁻¹) ^ 3) := by
    rw [hpower]
    nlinarith [hC.le]
  calc
    _ ≤ E * (∑' k : MaxwellMomentum, lineWeight m (L / 4) k) :=
      (hf.tsum_le_tsum hpoint hmajor.summable).trans_eq hmajor.tsum_eq
    _ ≤ E * (C * (1 + ((L / 4)⁻¹) ^ 3)) :=
      mul_le_mul_of_nonneg_left hbound hE
    _ ≤ E * ((64 * C) * (1 + (L⁻¹) ^ 3)) :=
      mul_le_mul_of_nonneg_left hscale hE
    _ = _ := by dsimp [E]; ring

def maxwellWeightedChargedLine (s m L : ℝ) (k : MaxwellMomentum) : ℝ :=
  (1 + latticeFrequency k) ^ s * lineWeight m L k

theorem maxwell_weighted_charged_line_nonnegative (s m L : ℝ) (k : MaxwellMomentum) :
    0 ≤ maxwellWeightedChargedLine s m L k := by
  have hk : 0 ≤ latticeFrequency k := by
    rw [← maxwell_momentum_lattice_length]
    exact norm_nonneg _
  exact mul_nonneg (Real.rpow_nonneg (by linarith) s) (lineWeight_nonnegative m L k)

/-- Elementary comparison with the existing weighted shell theorem.
The massive zero mode is retained explicitly. -/
theorem maxwell_weighted_charged_line_domination {m L : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (s : ℝ) (k : MaxwellMomentum) :
    maxwellWeightedChargedLine s m L k ≤
      (if k = 0 then m⁻¹ else 0) + 2 * weightedLine (s + 1) L k := by
  by_cases hk : k = 0
  · subst k
    simp [maxwellWeightedChargedLine, lineWeight, latticeFrequency,
      Real.sqrt_sq hm.le, one_div]
  have hr : 0 < latticeFrequency k := by
    rw [← maxwell_momentum_lattice_length]
    exact zero_lt_one.trans_le (maxwell_nonzero_momentum_gap hk)
  let r := latticeFrequency k
  let e := Real.exp (-2 * L * r)
  have he : e ≤ 1 := Real.exp_le_one_iff.mpr (by
    nlinarith [mul_nonneg hL hr.le])
  have hroot : r ≤ Real.sqrt (m ^ 2 + r ^ 2) :=
    (Real.le_sqrt hr.le (by positivity)).mpr (by linarith [sq_nonneg m])
  have hb : lineWeight m L k ≤ 2 * weightedLine 1 L k := by
    simp only [lineWeight, weightedLine, Real.rpow_one, curvatureLine, curvatureCovariance]
    change e / Real.sqrt (m ^ 2 + r ^ 2) ≤
      2 * ((1 + r) * (e * (r ^ 2 * (1 + e))⁻¹))
    calc
      _ ≤ e / r := div_le_div_of_nonneg_left (Real.exp_pos _).le hr hroot
      _ ≤ _ := by
        have hcomp : r * (1 + e) ≤ 2 * (1 + r) := by
          nlinarith [mul_le_mul_of_nonneg_left he hr.le]
        have hpos : 0 < r ^ 2 * (1 + e) := by dsimp [r, e]; positivity
        rw [show 2 * ((1 + r) * (e * (r ^ 2 * (1 + e))⁻¹)) =
          e * (2 * (1 + r)) / (r ^ 2 * (1 + e)) by ring]
        apply (div_le_div_iff₀ hr hpos).mpr
        nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos (-2 * L * r)).le hr.le)
          (sub_nonneg.mpr hcomp)]
  have hp : 0 < 1 + latticeFrequency k := by linarith
  simp only [if_neg hk, zero_add]
  calc
    _ ≤ (1 + latticeFrequency k) ^ s * (2 * weightedLine 1 L k) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hp.le s)
    _ = _ := by
      simp only [weightedLine, Real.rpow_add hp, Real.rpow_one]
      ring

private theorem maxwell_one_add_rpow_bound {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (1 + x) ^ t ≤ (2 : ℝ) ^ t * (1 + x ^ t) := by
  by_cases h : x ≤ 1
  · calc
      _ ≤ (2 : ℝ) ^ t := Real.rpow_le_rpow (by linarith) (by linarith) ht
      _ ≤ _ := le_mul_of_one_le_right (Real.rpow_nonneg (by norm_num) _)
        (by linarith [Real.rpow_nonneg hx t])
  · have h1 : 1 ≤ x := (lt_of_not_ge h).le
    calc
      _ ≤ (2 * x) ^ t := Real.rpow_le_rpow (by linarith) (by linarith) ht
      _ = (2 : ℝ) ^ t * x ^ t := Real.mul_rpow (by norm_num) hx
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)
        (Real.rpow_nonneg (by norm_num) _)

/-- Inserting a real nonnegative momentum power changes the sharp
inverse-depth exponent from three to `3+s`, with no extra hypothesis. -/
theorem maxwell_weighted_charged_line_sum {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) :
    ∃ C > 0, ∀ L > 0, Summable (maxwellWeightedChargedLine s m L) ∧
      (∑' k, maxwellWeightedChargedLine s m L k) ≤ C * (1 + (L⁻¹) ^ (3 + s)) := by
  obtain ⟨K, hK, H⟩ := full_weighted_line_bound (s := s + 1) (by linarith)
  refine ⟨(m⁻¹ + 2 * K) * (2 : ℝ) ^ (3 + s), by positivity, ?_⟩
  intro L hL
  obtain ⟨hcurv, hsum⟩ := H hL
  rw [show (2 : ℝ) + (s + 1) = 3 + s by ring] at hsum
  let δ := fun k : MaxwellMomentum => if k = 0 then m⁻¹ else 0
  have hmajor := (hasSum_ite_eq (0 : MaxwellMomentum) m⁻¹).add (hcurv.hasSum.mul_left 2)
  have hpoint (k : MaxwellMomentum) :
      maxwellWeightedChargedLine s m L k ≤ δ k + 2 * weightedLine (s + 1) L k :=
    maxwell_weighted_charged_line_domination hm hL.le s k
  have hweighted := Summable.of_nonneg_of_le
    (maxwell_weighted_charged_line_nonnegative s m L) hpoint hmajor.summable
  refine ⟨hweighted, ?_⟩
  have hpower : 1 ≤ (1 + L⁻¹) ^ (3 + s) :=
    Real.one_le_rpow (by linarith [inv_nonneg.mpr hL.le]) (by linarith)
  calc
    _ ≤ m⁻¹ + 2 * ∑' k, weightedLine (s + 1) L k :=
      (hweighted.tsum_le_tsum hpoint hmajor.summable).trans hmajor.tsum_eq.le
    _ ≤ m⁻¹ + 2 * (K * (1 + L⁻¹) ^ (3 + s)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hsum (by norm_num)) _
    _ ≤ m⁻¹ * (1 + L⁻¹) ^ (3 + s) + 2 * (K * (1 + L⁻¹) ^ (3 + s)) :=
      add_le_add_right (le_mul_of_one_le_right (inv_nonneg.mpr hm.le) hpower) _
    _ = (m⁻¹ + 2 * K) * (1 + L⁻¹) ^ (3 + s) := by ring
    _ ≤ (m⁻¹ + 2 * K) * ((2 : ℝ) ^ (3 + s) * (1 + (L⁻¹) ^ (3 + s))) :=
      mul_le_mul_of_nonneg_left
        (maxwell_one_add_rpow_bound (inv_nonneg.mpr hL.le) (by linarith)) (by positivity)
    _ = _ := by ring

/-- The inserted momentum weight is integrable under the source's
common-depth hypothesis. Only the indicated inverse moment near zero
is used; finiteness of the law controls the entire large-depth tail. -/
theorem maxwell_weighted_charged_line_shared_depth {m s : ℝ}
    (hm : 0 < m) (hs : 0 ≤ s) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 + s)) ∂ν) < ⊤) :
    (∫⁻ L in Ioi (0 : ℝ), ∑' k : MaxwellMomentum,
      ENNReal.ofReal (maxwellWeightedChargedLine s m L k) ∂ν) < ⊤ := by
  obtain ⟨C, hC, H⟩ := maxwell_weighted_charged_line_sum hm hs
  have ht : 0 ≤ (3 : ℝ) + s := by linarith
  have hmom : (∫⁻ L in Ioi (0 : ℝ), ENNReal.ofReal ((L⁻¹) ^ (3 + s)) ∂ν) < ⊤ := by
    rw [← Ioc_union_Ioi_eq_Ioi (a := 0) (b := 1) zero_le_one,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    apply ENNReal.add_lt_top.mpr ⟨moment, ?_⟩
    apply lt_of_le_of_lt (b := ∫⁻ _ in Ioi (1 : ℝ), (1 : ℝ≥0∞) ∂ν)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioi] with L hL
      apply (ENNReal.ofReal_le_ofReal _).trans_eq ENNReal.ofReal_one
      exact Real.rpow_le_one (inv_nonneg.mpr (zero_lt_one.trans hL).le)
        (inv_le_one_of_one_le₀ hL.le) ht
    · simp
  apply lt_of_le_of_lt (b := ∫⁻ L in Ioi (0 : ℝ),
    ENNReal.ofReal C * (1 + ENNReal.ofReal ((L⁻¹) ^ (3 + s))) ∂ν)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioi] with L hL
    obtain ⟨hsum, hbound⟩ := H L hL
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (maxwell_weighted_charged_line_nonnegative s m L) hsum]
    refine (ENNReal.ofReal_le_ofReal hbound).trans_eq ?_
    rw [ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (inv_nonneg.mpr hL.le) _),
      ENNReal.ofReal_one]
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left measurable_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨by simp, hmom⟩)

private theorem maxwell_assignment_product_sum (f : MaxwellMomentum → ℝ≥0∞) (n : ℕ) :
    (∑' q : Fin n → MaxwellMomentum, ∏ i, f (q i)) = (∑' k, f k) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => MaxwellMomentum)
    rw [← e.tsum_eq, ENNReal.tsum_prod']
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, ENNReal.tsum_mul_left, ih,
      ENNReal.tsum_mul_right, pow_succ']

def maxwellWeightedRoutingMass {I V : ℕ} {incoming outgoing : Fin V → Port I}
    {ok : (Fin I → MaxwellMomentum) → (Fin V → MaxwellMomentum) → Prop}
    (s m L : ℝ) (r : Routing incoming outgoing ok) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (maxwellWeightedChargedLine s m L (r.matter i))

/-- Weighted routings use the same injective matter-momentum map.
Every photon transfer and admissibility constraint is removed only
after the positive charged-line weights have been formed. -/
theorem maxwell_weighted_routing_sum {I V : ℕ} {incoming outgoing : Fin V → Port I}
    {ok : (Fin I → MaxwellMomentum) → (Fin V → MaxwellMomentum) → Prop}
    {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) :
    ∃ C > 0, ∀ L > 0,
      (∑' r : Routing incoming outgoing ok, maxwellWeightedRoutingMass s m L r) ≤
        ENNReal.ofReal ((C * (1 + (L⁻¹) ^ (3 + s))) ^ I) := by
  obtain ⟨C, hC, H⟩ := maxwell_weighted_charged_line_sum hm hs
  refine ⟨C, hC, ?_⟩
  intro L hL
  obtain ⟨hsum, hbound⟩ := H L hL
  calc
    _ ≤ ∑' q : Fin I → MaxwellMomentum,
        ∏ i, ENNReal.ofReal (maxwellWeightedChargedLine s m L (q i)) :=
      ENNReal.tsum_comp_le_tsum_of_injective matter_injective _
    _ = (ENNReal.ofReal (∑' k, maxwellWeightedChargedLine s m L k)) ^ I := by
      rw [maxwell_assignment_product_sum (fun k => ENNReal.ofReal (maxwellWeightedChargedLine s m L k)) I,
        ENNReal.ofReal_tsum_of_nonneg
          (maxwell_weighted_charged_line_nonnegative s m L) hsum]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_pow
        (tsum_nonneg (maxwell_weighted_charged_line_nonnegative s m L))]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        (tsum_nonneg (maxwell_weighted_charged_line_nonnegative s m L)) hbound I)

theorem maxwell_weighted_routing_shared_depth {I V : ℕ}
    {incoming outgoing : Fin V → Port I}
    {ok : (Fin I → MaxwellMomentum) → (Fin V → MaxwellMomentum) → Prop}
    {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((L⁻¹) ^ ((3 + s) * (I : ℝ))) ∂ν) < ⊤) :
    (∫⁻ L in Ioi (0 : ℝ), ∑' r : Routing incoming outgoing ok,
      maxwellWeightedRoutingMass s m L r ∂ν) < ⊤ := by
  obtain ⟨C, hC, H⟩ := maxwell_weighted_routing_sum
    (incoming := incoming) (outgoing := outgoing) (ok := ok) hm hs
  let K := C ^ I * 2 ^ (I - 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ht : 0 ≤ (3 + s) * (I : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hp (L : ℝ) (hL : 0 < L) :
      (C * (1 + (L⁻¹) ^ (3 + s))) ^ I ≤
        K * (1 + (L⁻¹) ^ ((3 + s) * (I : ℝ))) := by
    rw [mul_pow]
    have he : ((L⁻¹) ^ (3 + s)) ^ I = (L⁻¹) ^ ((3 + s) * (I : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hL.le)]
    have h := add_pow_le (by norm_num : (0 : ℝ) ≤ 1)
      (Real.rpow_nonneg (inv_nonneg.mpr hL.le) (3 + s)) I
    simpa only [one_pow, K, mul_assoc, he] using
      mul_le_mul_of_nonneg_left h (pow_nonneg hC.le I)
  have hmom : (∫⁻ L in Ioi (0 : ℝ),
      ENNReal.ofReal ((L⁻¹) ^ ((3 + s) * (I : ℝ))) ∂ν) < ⊤ := by
    rw [← Ioc_union_Ioi_eq_Ioi (a := 0) (b := 1) zero_le_one,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    apply ENNReal.add_lt_top.mpr ⟨moment, ?_⟩
    apply lt_of_le_of_lt (b := ∫⁻ _ in Ioi (1 : ℝ), (1 : ℝ≥0∞) ∂ν)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioi] with L hL
      apply (ENNReal.ofReal_le_ofReal _).trans_eq ENNReal.ofReal_one
      exact Real.rpow_le_one (inv_nonneg.mpr (zero_lt_one.trans hL).le)
        (inv_le_one_of_one_le₀ hL.le) ht
    · simp
  apply lt_of_le_of_lt (b := ∫⁻ L in Ioi (0 : ℝ),
    ENNReal.ofReal K * (1 + ENNReal.ofReal ((L⁻¹) ^ ((3 + s) * (I : ℝ)))) ∂ν)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioi] with L hL
    refine (H L hL).trans ((ENNReal.ofReal_le_ofReal (hp L hL)).trans_eq ?_)
    rw [ENNReal.ofReal_mul hK,
      ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (inv_nonneg.mpr hL.le) _),
      ENNReal.ofReal_one]
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left measurable_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨by simp, hmom⟩)

def maxwellWeightedGraphAmplitude {I E : ℕ} (g : MaxwellGraphIncidence I E)
    (s m L : ℝ) (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    {ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop}
    (r : Routing g.inPort g.outPort ok) : ℂ :=
  ((∏ i, (1 + latticeFrequency (r.matter i)) ^ s : ℝ) : ℂ) *
    maxwellGraphPairingAmplitude g m L K a b μ P r

/-- The weighted graph estimate is derived from the previously
constructed physical amplitude. Its budget is not supplied as a premise. -/
theorem maxwell_weighted_graph_amplitude_bound {I E : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (g : MaxwellGraphIncidence I E) (s : ℝ)
    (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    {ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop}
    (r : Routing g.inPort g.outPort ok) :
    ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖ ≤
      (‖K‖ * (2 : ℝ) ^ P.length * (m⁻¹) ^ E) *
        ∏ i, maxwellWeightedChargedLine s m L (r.matter i) := by
  have hweight : 0 ≤ ∏ i, (1 + latticeFrequency (r.matter i)) ^ s := by
    apply Finset.prod_nonneg
    intro i _
    apply Real.rpow_nonneg
    rw [← maxwell_momentum_lattice_length]
    positivity
  rw [maxwellWeightedGraphAmplitude, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hweight]
  apply (mul_le_mul_of_nonneg_left
    (maxwell_graph_pairing_amplitude_bound hm hL g K a b μ P r) hweight).trans_eq
  simp only [maxwellWeightedChargedLine, Finset.prod_mul_distrib]
  ring

theorem maxwell_weighted_graph_sum_le_mass {I E : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (g : MaxwellGraphIncidence I E) (s : ℝ)
    (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) :
    (∑' r : Routing g.inPort g.outPort ok,
      ENNReal.ofReal ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖) ≤
      ENNReal.ofReal (‖K‖ * (2 : ℝ) ^ P.length * (m⁻¹) ^ E) *
        ∑' r : Routing g.inPort g.outPort ok, maxwellWeightedRoutingMass s m L r := by
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro r
  refine (ENNReal.ofReal_le_ofReal
    (maxwell_weighted_graph_amplitude_bound hm hL g s K a b μ P r)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg]
  · rfl
  · exact fun i _ => maxwell_weighted_charged_line_nonnegative s m L (r.matter i)

theorem maxwell_weighted_graph_absolute_sum {I E : ℕ} {m L s : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hs : 0 ≤ s) (g : MaxwellGraphIncidence I E)
    (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) :
    (∑' r : Routing g.inPort g.outPort ok,
      ENNReal.ofReal ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖) < ⊤ := by
  obtain ⟨C, hC, H⟩ := maxwell_weighted_routing_sum
    (incoming := g.inPort) (outgoing := g.outPort) (ok := ok) hm hs
  exact (maxwell_weighted_graph_sum_le_mass hm hL.le g s K a b μ P ok).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((H L hL).trans_lt ENNReal.ofReal_lt_top))

theorem maxwell_weighted_graph_summable {I E : ℕ} {m L s : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hs : 0 ≤ s) (g : MaxwellGraphIncidence I E)
    (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) :
    Summable (fun r : Routing g.inPort g.outPort ok =>
      maxwellWeightedGraphAmplitude g s m L K a b μ P r) := by
  have h := ENNReal.summable_toReal
    (maxwell_weighted_graph_absolute_sum hm hL hs g K a b μ P ok).ne
  have hn : Summable (fun r : Routing g.inPort g.outPort ok =>
      ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h
  exact hn.of_norm

/-- The same physical graph with an arbitrary nonnegative real
momentum power on every internal charged line uses only inverse
moment `(3+s)I` of the single common positive depth. -/
theorem maxwell_weighted_graph_shared_depth {I E : ℕ} {m s : ℝ}
    (hm : 0 < m) (hs : 0 ≤ s) (g : MaxwellGraphIncidence I E)
    (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((L⁻¹) ^ ((3 + s) * (I : ℝ))) ∂ν) < ⊤) :
    (∫⁻ L in Ioi (0 : ℝ), ∑' r : Routing g.inPort g.outPort ok,
      ENNReal.ofReal ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖ ∂ν) < ⊤ := by
  apply lt_of_le_of_lt (b := ∫⁻ L in Ioi (0 : ℝ),
    ENNReal.ofReal (‖K‖ * (2 : ℝ) ^ P.length * (m⁻¹) ^ E) *
      ∑' r : Routing g.inPort g.outPort ok, maxwellWeightedRoutingMass s m L r ∂ν)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioi] with L hL
    exact maxwell_weighted_graph_sum_le_mass hm hL.le g s K a b μ P ok
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (maxwell_weighted_routing_shared_depth
        (incoming := g.inPort) (outgoing := g.outPort) (ok := ok) hm hs ν moment)

/-- The complete high-momentum tail of the physical graph, before
any finite carrier cutoff is imposed. -/
def maxwellGraphMomentumTail {I E : ℕ} (g : MaxwellGraphIncidence I E)
    (m L R : ℝ) (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) : ℝ≥0∞ :=
  ∑' r : Routing g.inPort g.outPort ok,
    if ∃ i, R ≤ latticeFrequency (r.matter i) then
      ENNReal.ofReal ‖maxwellGraphPairingAmplitude g m L K a b μ P r‖ else 0

private theorem maxwell_weighted_tail_term {I E : ℕ} {s R : ℝ}
    (hs : 0 ≤ s) (hR : 0 ≤ R) (g : MaxwellGraphIncidence I E)
    (m L : ℝ) (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    {ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop}
    (r : Routing g.inPort g.outPort ok)
    (hr : ∃ i, R ≤ latticeFrequency (r.matter i)) :
    ‖maxwellGraphPairingAmplitude g m L K a b μ P r‖ ≤
      (1 + R) ^ (-s) * ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖ := by
  let w := fun i : Fin I => (1 + latticeFrequency (r.matter i)) ^ s
  have hw (i : Fin I) : 1 ≤ w i := by
    apply Real.one_le_rpow _ hs
    rw [← maxwell_momentum_lattice_length]
    linarith [norm_nonneg (maxwellMomentum (r.matter i))]
  have hprod : 0 ≤ ∏ i, w i := Finset.prod_nonneg fun i _ => zero_le_one.trans (hw i)
  obtain ⟨i, hi⟩ := hr
  have hsingle : w i ≤ ∏ j, w j := by
    calc
      _ = ∏ j : Fin I, if j = i then w i else 1 := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod
        · intro j _
          split_ifs
          · exact zero_le_one.trans (hw i)
          · exact zero_le_one
        · intro j _
          split_ifs with hji
          · subst j
            exact le_rfl
          · exact hw j
  have hweight : (1 + R) ^ s ≤ ∏ j, w j :=
    (Real.rpow_le_rpow (by linarith) (by linarith) hs).trans hsingle
  have hnorm : ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖ =
      (∏ i, w i) * ‖maxwellGraphPairingAmplitude g m L K a b μ P r‖ := by
    rw [maxwellWeightedGraphAmplitude, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hprod]
  have hpos : 0 < (1 + R) ^ s := Real.rpow_pos_of_pos (by linarith) s
  have hmul : ‖maxwellGraphPairingAmplitude g m L K a b μ P r‖ * (1 + R) ^ s ≤
      ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖ := by
    rw [hnorm, mul_comm]
    exact mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
  calc
    _ ≤ ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖ / (1 + R) ^ s :=
      (le_div_iff₀ hpos).mpr hmul
    _ = _ := by rw [Real.rpow_neg (by linarith)]; ring

/-- A positive momentum power supplies an explicit decaying bound
for the full momentum tail; the constant is independent of a cutoff. -/
theorem maxwell_graph_momentum_tail_bound {I E : ℕ} {s R : ℝ}
    (hs : 0 ≤ s) (hR : 0 ≤ R) (g : MaxwellGraphIncidence I E)
    (m L : ℝ) (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) :
    maxwellGraphMomentumTail g m L R K a b μ P ok ≤
      ENNReal.ofReal ((1 + R) ^ (-s)) *
        ∑' r : Routing g.inPort g.outPort ok,
          ENNReal.ofReal ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖ := by
  rw [maxwellGraphMomentumTail, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro r
  split_ifs with hr
  · refine (ENNReal.ofReal_le_ofReal
      (maxwell_weighted_tail_term hs hR g m L K a b μ P r hr)).trans_eq ?_
    exact ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)
  · exact zero_le _

/-- Every finite carrier restriction has the same tail majorant. -/
theorem maxwell_graph_cutoff_momentum_tail_bound {I E : ℕ} {s R : ℝ}
    (hs : 0 ≤ s) (hR : 0 ≤ R) (g : MaxwellGraphIncidence I E)
    (m L : ℝ) (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop)
    (t : Finset (Routing g.inPort g.outPort ok)) :
    (∑ r ∈ t, if ∃ i, R ≤ latticeFrequency (r.matter i) then
      ENNReal.ofReal ‖maxwellGraphPairingAmplitude g m L K a b μ P r‖ else 0) ≤
      ENNReal.ofReal ((1 + R) ^ (-s)) *
        ∑' r : Routing g.inPort g.outPort ok,
          ENNReal.ofReal ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖ := by
  exact (ENNReal.sum_le_tsum t).trans
    (maxwell_graph_momentum_tail_bound hs hR g m L K a b μ P ok)

theorem maxwell_graph_momentum_tail_shared_depth_bound {I E : ℕ} {s R : ℝ}
    (hs : 0 ≤ s) (hR : 0 ≤ R) (g : MaxwellGraphIncidence I E)
    (m : ℝ) (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop)
    (ν : Measure ℝ) :
    (∫⁻ L in Ioi (0 : ℝ), maxwellGraphMomentumTail g m L R K a b μ P ok ∂ν) ≤
      ENNReal.ofReal ((1 + R) ^ (-s)) *
        ∫⁻ L in Ioi (0 : ℝ), ∑' r : Routing g.inPort g.outPort ok,
          ENNReal.ofReal ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖ ∂ν := by
  calc
    _ ≤ ∫⁻ L in Ioi (0 : ℝ), ENNReal.ofReal ((1 + R) ^ (-s)) *
        ∑' r : Routing g.inPort g.outPort ok,
          ENNReal.ofReal ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖ ∂ν :=
      lintegral_mono fun L => maxwell_graph_momentum_tail_bound hs hR g m L K a b μ P ok
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The complete shared-depth tail tends to zero. Together with
the finite-cutoff inequality this is uniform in every carrier cutoff. -/
theorem maxwell_graph_momentum_tail_tendsto_zero {I E : ℕ} {m s : ℝ}
    (hm : 0 < m) (hs : 0 < s) (g : MaxwellGraphIncidence I E)
    (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((L⁻¹) ^ ((3 + s) * (I : ℝ))) ∂ν) < ⊤) :
    Tendsto (fun R : ℝ => ∫⁻ L in Ioi (0 : ℝ),
      maxwellGraphMomentumTail g m L R K a b μ P ok ∂ν) atTop (𝓝 0) := by
  let M := ∫⁻ L in Ioi (0 : ℝ), ∑' r : Routing g.inPort g.outPort ok,
    ENNReal.ofReal ‖maxwellWeightedGraphAmplitude g s m L K a b μ P r‖ ∂ν
  have hM : M < ⊤ := maxwell_weighted_graph_shared_depth hm hs.le g K a b μ P ok ν moment
  have hshift : Tendsto (fun R : ℝ => 1 + R) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have hdecay : Tendsto (fun R : ℝ => ENNReal.ofReal ((1 + R) ^ (-s))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop hs).comp hshift)
  have hmajor : Tendsto (fun R : ℝ => ENNReal.ofReal ((1 + R) ^ (-s)) * M)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const (b := M) hdecay (Or.inr hM.ne)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
  · exact Eventually.of_forall fun _ => zero_le _
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact maxwell_graph_momentum_tail_shared_depth_bound hs.le hR g m K a b μ P ok ν

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted Maxwell bound audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_transverse_matrix_adjoint,
    `UV.ExpandedFredholm.maxwell_transverse_matrix_square,
    `UV.ExpandedFredholm.maxwell_transverse_matrix_norm_le,
    `UV.ExpandedFredholm.maxwell_photon_covariance_matrix_apply,
    `UV.ExpandedFredholm.maxwell_photon_covariance_norm_le_inverse_square,
    `UV.ExpandedFredholm.maxwell_photon_covariance_norm_le_one,
    `UV.ExpandedFredholm.maxwell_shifted_charged_line_bound,
    `UV.ExpandedFredholm.maxwell_shifted_charged_line_sum,
    `UV.ExpandedFredholm.maxwell_weighted_charged_line_domination,
    `UV.ExpandedFredholm.maxwell_weighted_charged_line_sum,
    `UV.ExpandedFredholm.maxwell_weighted_charged_line_shared_depth,
    `UV.ExpandedFredholm.maxwell_weighted_routing_sum,
    `UV.ExpandedFredholm.maxwell_weighted_routing_shared_depth,
    `UV.ExpandedFredholm.maxwell_weighted_graph_amplitude_bound,
    `UV.ExpandedFredholm.maxwell_weighted_graph_absolute_sum,
    `UV.ExpandedFredholm.maxwell_weighted_graph_summable,
    `UV.ExpandedFredholm.maxwell_weighted_graph_shared_depth,
    `UV.ExpandedFredholm.maxwell_graph_momentum_tail_bound,
    `UV.ExpandedFredholm.maxwell_graph_cutoff_momentum_tail_bound,
    `UV.ExpandedFredholm.maxwell_graph_momentum_tail_shared_depth_bound,
    `UV.ExpandedFredholm.maxwell_graph_momentum_tail_tendsto_zero]
  for name in roots do
    unless env.contains name do throwError "Missing weighted Maxwell bound root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted Maxwell bound axiom {dependency}"
  Lean.logInfo m!"Weighted Maxwell bound roots passed: {roots.size}"
  Lean.logInfo m!"Weighted Maxwell bound namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted Maxwell bound transitive axioms: {state.axioms.toList}"
