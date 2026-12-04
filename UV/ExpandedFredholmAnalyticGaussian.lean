import UV.ExpandedFredholmAnalyticDeterminant
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.Liouville

/-! Gaussian averaging of ordinary nuclear Fredholm determinants.

Fernique's theorem supplies the exponential domination used here. The
linear nuclear family is explicit; identifying a physical Maxwell/Dirac
partition with this family remains a separate obligation. In particular,
these results do not assert the positivity or graph-transfer clauses of
the manuscript's `thm:g5M-Dirac`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology InnerProductSpace

namespace UV.ExpandedFredholm

section GaussianDomination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- Fernique's quadratic exponential moment implies every linear
exponential moment, including arbitrarily large positive parameters. -/
theorem gaussian_integrable_exp_norm (μ : Measure E) [IsGaussian μ] (a : ℝ) :
    Integrable (fun x : E => Real.exp (a * ‖x‖)) μ := by
  obtain ⟨C, hC, hI⟩ := IsGaussian.exists_integrable_exp_sq μ
  let B : ℝ := C⁻¹ * (a / 2) ^ 2
  have hb (x : E) :
      ‖Real.exp (a * ‖x‖)‖ ≤ Real.exp B * Real.exp (C * ‖x‖ ^ 2) := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := two_mul_le_add_mul_sq (a := ‖x‖) (b := a / 2) hC
    dsimp [B]
    nlinarith only [h]
  exact (hI.const_mul (Real.exp B)).mono' (by fun_prop)
    (Eventually.of_forall hb)

/-- Averaging a jointly continuous entire family with a linear Gaussian
exponential bound preserves entire dependence on the complex parameter.
The derivative bound is derived from Cauchy's estimate, not assumed. -/
theorem gaussian_average_differentiable (μ : Measure E) [IsGaussian μ]
    (F : E → ℂ → ℂ) (hcont : Continuous F.uncurry)
    (hent : ∀ x, Differentiable ℂ (F x)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x z, ‖F x z‖ ≤ Real.exp (C * ‖z‖ * ‖x‖)) :
    Differentiable ℂ (fun z : ℂ => ∫ x, F x z ∂μ) := by
  have hm (z : ℂ) : AEStronglyMeasurable (fun x => F x z) μ :=
    (hcont.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
  have hd (z : ℂ) : AEStronglyMeasurable (fun x => deriv (F x) z) μ :=
    ((measurable_deriv_with_param hcont).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hI (z : ℂ) : Integrable (fun x => F x z) μ :=
    (gaussian_integrable_exp_norm μ (C * ‖z‖)).mono' (hm z)
      (Eventually.of_forall fun x => hb x z)
  intro z₀
  let B : E → ℝ := fun x => Real.exp (C * (‖z₀‖ + 2) * ‖x‖)
  have hB : Integrable B μ := gaussian_integrable_exp_norm μ (C * (‖z₀‖ + 2))
  have hder (x : E) (z : ℂ) (hz : z ∈ ball z₀ 1) :
      ‖deriv (F x) z‖ ≤ B x := by
    have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hz' : ‖z - z₀‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hz
      have hn := norm_add_le (z - z₀) z₀
      rw [sub_add_cancel] at hn
      linarith
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (f := F x) (c := z) (R := 1) (C := B x) zero_lt_one (hent x).diffContOnCl
      (fun w hw => by
        have hw' : ‖w - z‖ = 1 := by simpa only [mem_sphere, dist_eq_norm] using hw
        have hwn : ‖w‖ ≤ ‖z₀‖ + 2 := by
          have hn := norm_add_le (w - z) z
          rw [sub_add_cancel] at hn
          linarith
        exact (hb x w).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwn hC)
            (norm_nonneg x))))
    simpa only [div_one] using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun z x => F x z) (F' := fun z x => deriv (F x) z)
    (x₀ := z₀) (ε := 1) (bound := B) zero_lt_one
    (Eventually.of_forall hm) (hI z₀) (hd z₀)
    (Eventually.of_forall hder) hB
    (Eventually.of_forall fun x z _ => (hent x z).hasDerivAt)).2.differentiableAt

end GaussianDomination

section LinearNuclearFamily

variable {I E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem linear_nuclear_weight_le (v : I → H) (L : I → E →L[ℝ] H) (i : I) (x : E) :
    ‖v i‖ * ‖L i x‖ ≤ (‖v i‖ * ‖L i‖) * ‖x‖ := by
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left ((L i).le_opNorm x) (norm_nonneg (v i))

theorem linear_nuclear_summable (v : I → H) (L : I → E →L[ℝ] H)
    (hs : Summable (fun i => ‖v i‖ * ‖L i‖)) (x : E) :
    Summable (fun i => ‖v i‖ * ‖L i x‖) :=
  (hs.mul_right ‖x‖).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun i => linear_nuclear_weight_le v L i x)

theorem linear_nuclear_tsum_le (v : I → H) (L : I → E →L[ℝ] H)
    (hs : Summable (fun i => ‖v i‖ * ‖L i‖)) (x : E) :
    (∑' i, ‖v i‖ * ‖L i x‖) ≤ (∑' i, ‖v i‖ * ‖L i‖) * ‖x‖ := by
  have h := Summable.tsum_le_tsum (fun i => linear_nuclear_weight_le v L i x)
    (linear_nuclear_summable v L hs x) (hs.mul_right ‖x‖)
  simpa only [tsum_mul_right] using h

variable [InnerProductSpace ℂ H] [DecidableEq I]

theorem linear_nuclear_minor_continuous (v : I → H) (L : I → E →L[ℝ] H)
    (t : Finset I) : Continuous (fun x : E => nuclearMinor v (fun i => L i x) t) := by
  unfold nuclearMinor
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_const.inner (L j).continuous).neg

theorem linear_nuclear_det_bound (v : I → H) (L : I → E →L[ℝ] H)
    (hs : Summable (fun i => ‖v i‖ * ‖L i‖)) (x : E) (z : ℂ) :
    ‖SectorPlane.schurNuclearDet v (fun i => z • L i x)‖ ≤
      Real.exp ((∑' i, ‖v i‖ * ‖L i‖) * ‖z‖ * ‖x‖) := by
  calc
    _ ≤ Real.exp (‖z‖ * ∑' i, ‖v i‖ * ‖L i x‖) :=
      nuclear_det_global_bound v (fun i => L i x) (linear_nuclear_summable v L hs x) z
    _ ≤ Real.exp (‖z‖ * ((∑' i, ‖v i‖ * ‖L i‖) * ‖x‖)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (linear_nuclear_tsum_le v L hs x) (norm_nonneg z))
    _ = _ := by congr 1; ring

/-- The determinant is jointly continuous in the Gaussian field variable
and in the complex coupling. The proof uses locally uniform convergence
of the actual principal-minor series. -/
theorem linear_nuclear_det_continuous (v : I → H) (L : I → E →L[ℝ] H)
    (hs : Summable (fun i => ‖v i‖ * ‖L i‖)) :
    Continuous (fun p : E × ℂ =>
      SectorPlane.schurNuclearDet v (fun i => p.2 • L i p.1)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let R : ℝ := ‖p.1‖ + ‖p.2‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let K : Set (E × ℂ) := ball (0 : E) R ×ˢ ball (0 : ℂ) R
  have hK : IsOpen K := isOpen_ball.prod isOpen_ball
  have hp : p ∈ K := by
    constructor
    · change dist p.1 0 < R
      rw [dist_zero_right]
      dsimp [R]
      linarith [norm_nonneg p.2]
    · change dist p.2 0 < R
      rw [dist_zero_right]
      dsimp [R]
      linarith [norm_nonneg p.1]
  have ht (t : Finset I) : Continuous (fun q : E × ℂ =>
      q.2 ^ t.card * nuclearMinor v (fun i => L i q.1) t) :=
    (continuous_snd.pow _).mul
      ((linear_nuclear_minor_continuous v L t).comp continuous_fst)
  have hu : Summable (fun t : Finset I => ∏ i ∈ t, R * (R * (‖v i‖ * ‖L i‖))) :=
    scaled_products_summable (fun i => R * (‖v i‖ * ‖L i‖))
      (fun i => mul_nonneg hR (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (hs.mul_left R) hR
  have hb (t : Finset I) (q : E × ℂ) (hq : q ∈ K) :
      ‖q.2 ^ t.card * nuclearMinor v (fun i => L i q.1) t‖ ≤
        ∏ i ∈ t, R * (R * (‖v i‖ * ‖L i‖)) := by
    have hx : ‖q.1‖ ≤ R := (show ‖q.1‖ < R by
      simpa only [mem_ball, dist_zero_right] using hq.1).le
    have hz : ‖q.2‖ ≤ R := (show ‖q.2‖ < R by
      simpa only [mem_ball, dist_zero_right] using hq.2).le
    apply coupling_term_norm_le (nuclearMinor v (fun i => L i q.1))
      (fun i => R * (‖v i‖ * ‖L i‖)) _ hR hz t
    intro s
    apply (nuclear_minor_norm_le v (fun i => L i q.1) s).trans
    apply Finset.prod_le_prod
      (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro i _
    calc
      _ ≤ (‖v i‖ * ‖L i‖) * ‖q.1‖ := linear_nuclear_weight_le v L i q.1
      _ ≤ (‖v i‖ * ‖L i‖) * R :=
        mul_le_mul_of_nonneg_left hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := mul_comm _ _
  have hc := continuousOn_tsum (fun t => (ht t).continuousOn) hu hb
  simpa only [nuclear_det_eq_couplingSeries, couplingSeries] using
    hc.continuousAt (hK.mem_nhds hp)

variable [MeasurableSpace E]

/-- The actual Gaussian average of the ordinary Fredholm determinant of
an explicitly given linear nuclear family. -/
def gaussianNuclearAverage (μ : Measure E) (v : I → H) (L : I → E →L[ℝ] H)
    (z : ℂ) : ℂ :=
  ∫ x, SectorPlane.schurNuclearDet v (fun i => z • L i x) ∂μ

theorem gaussian_nuclear_average_zero (μ : Measure E) [IsProbabilityMeasure μ]
    (v : I → H) (L : I → E →L[ℝ] H) : gaussianNuclearAverage μ v L 0 = 1 := by
  unfold gaussianNuclearAverage
  simp_rw [nuclear_det_zero]
  simp

variable [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem gaussian_nuclear_integrable (μ : Measure E) [IsGaussian μ]
    (v : I → H) (L : I → E →L[ℝ] H)
    (hs : Summable (fun i => ‖v i‖ * ‖L i‖)) (z : ℂ) :
    Integrable (fun x => SectorPlane.schurNuclearDet v (fun i => z • L i x)) μ := by
  apply (gaussian_integrable_exp_norm μ ((∑' i, ‖v i‖ * ‖L i‖) * ‖z‖)).mono'
  · exact ((linear_nuclear_det_continuous v L hs).comp
      (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
  · exact Eventually.of_forall fun x => linear_nuclear_det_bound v L hs x z

/-- Entire dependence after the Gaussian integration. No entireness or
exponential-integrability premise is supplied for the averaged function:
the former comes from the actual determinant, the latter from Fernique. -/
theorem gaussian_nuclear_average_differentiable (μ : Measure E) [IsGaussian μ]
    (v : I → H) (L : I → E →L[ℝ] H)
    (hs : Summable (fun i => ‖v i‖ * ‖L i‖)) :
    Differentiable ℂ (gaussianNuclearAverage μ v L) := by
  apply gaussian_average_differentiable μ
    (fun x z => SectorPlane.schurNuclearDet v (fun i => z • L i x))
    (linear_nuclear_det_continuous v L hs)
    (fun x => nuclear_det_differentiable v (fun i => L i x)
      (linear_nuclear_summable v L hs x))
    (tsum_nonneg fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun x z => linear_nuclear_det_bound v L hs x z)

theorem gaussian_nuclear_average_analyticAt (μ : Measure E) [IsGaussian μ]
    (v : I → H) (L : I → E →L[ℝ] H)
    (hs : Summable (fun i => ‖v i‖ * ‖L i‖)) (z : ℂ) :
    AnalyticAt ℂ (gaussianNuclearAverage μ v L) z :=
  (gaussian_nuclear_average_differentiable μ v L hs).analyticAt z

end LinearNuclearFamily

end UV.ExpandedFredholm
