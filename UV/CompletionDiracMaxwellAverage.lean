import UV.CompletionDiracMaxwellSymmetry

/-! Entire averaging of the explicit transverse Maxwell/Dirac determinant.

The random input is the countable Gaussian coordinate construction, whose
exponential norm moments were proved by weighted Jensen and Tonelli. No
Banach-space Gaussian-law hypothesis or entireness of the averaged
partition is assumed. The physical symmetry and chirality identities
prove strict positivity of this average at every real charge.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace

namespace UV.ExpandedFredholm

section Average

variable {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {μ : Measure Ω}

/-- Cauchy's derivative estimate derives the domination needed to
differentiate an entire family after an actual random substitution. -/
theorem random_entire_average_of_exponential_norm (X : Ω → E)
    (hX : AEStronglyMeasurable X μ)
    (hexp : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * ‖X ω‖)) μ)
    (F : E → ℂ → ℂ) (hcont : Continuous F.uncurry)
    (hent : ∀ x, Differentiable ℂ (F x)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x z, ‖F x z‖ ≤ Real.exp (C * ‖z‖ * ‖x‖)) :
    Differentiable ℂ (fun z : ℂ => ∫ ω, F (X ω) z ∂μ) := by
  borelize E
  have hm (z : ℂ) : AEStronglyMeasurable (fun ω => F (X ω) z) μ :=
    (hcont.comp (continuous_id.prodMk continuous_const)).comp_aestronglyMeasurable hX
  have hd (z : ℂ) : AEStronglyMeasurable (fun ω => deriv (F (X ω)) z) μ :=
    (((measurable_deriv_with_param hcont).comp
      (measurable_id.prodMk measurable_const)).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  have hI (z : ℂ) : Integrable (fun ω => F (X ω) z) μ :=
    (hexp (C * ‖z‖)).mono' (hm z) (Eventually.of_forall fun ω => hb (X ω) z)
  intro z₀
  let B : Ω → ℝ := fun ω => Real.exp (C * (‖z₀‖ + 2) * ‖X ω‖)
  have hB : Integrable B μ := hexp (C * (‖z₀‖ + 2))
  have hder (ω : Ω) (z : ℂ) (hz : z ∈ ball z₀ 1) :
      ‖deriv (F (X ω)) z‖ ≤ B ω := by
    have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hz' : ‖z - z₀‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hz
      have hn := norm_add_le (z - z₀) z₀
      rw [sub_add_cancel] at hn
      linarith
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (f := F (X ω)) (c := z) (R := 1) (C := B ω) zero_lt_one
      (hent (X ω)).diffContOnCl (fun w hw => by
        have hw' : ‖w - z‖ = 1 := by simpa only [mem_sphere, dist_eq_norm] using hw
        have hwn : ‖w‖ ≤ ‖z₀‖ + 2 := by
          have hn := norm_add_le (w - z) z
          rw [sub_add_cancel] at hn
          linarith
        exact (hb (X ω) w).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwn hC)
            (norm_nonneg (X ω)))))
    simpa only [div_one] using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun z ω => F (X ω) z)
    (F' := fun z ω => deriv (F (X ω)) z)
    (x₀ := z₀) (ε := 1) (bound := B) zero_lt_one
    (Eventually.of_forall hm) (hI z₀) (hd z₀)
    (Eventually.of_forall hder) hB
    (Eventually.of_forall fun ω z _ => (hent (X ω) z).hasDerivAt)).2.differentiableAt

end Average

def maxwellTransverseDiracMap {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (i : MaxwellNuclearIndex) : MaxwellCoefficientSpace →L[ℝ] MaxwellSpinorSpace :=
  ((freeDiracInverse hm maxwellMomentum).restrictScalars ℝ).comp
    (maxwellTransverseNuclearMap hL i)

theorem maxwell_transverse_dirac_map_summable {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    Summable (fun i => ‖maxwellNuclearLeft i‖ * ‖maxwellTransverseDiracMap hm hL i‖) := by
  let G := (freeDiracInverse hm maxwellMomentum).restrictScalars ℝ
  apply ((maxwell_transverse_nuclear_map_summable hL).mul_left ‖G‖).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i
  have h := mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_comp_le G (maxwellTransverseNuclearMap hL i))
    (norm_nonneg (maxwellNuclearLeft i))
  change ‖maxwellNuclearLeft i‖ * ‖G.comp (maxwellTransverseNuclearMap hL i)‖ ≤ _
  exact h.trans_eq (by ring)

def maxwellTransverseDiracDet {m L : ℝ} (hm : 0 < m) (_hL : 0 < L)
    (x : MaxwellCoefficientSpace) (z : ℂ) : ℂ :=
  diracNuclearDet hm maxwellMomentum maxwellNuclearLeft
    (fun i => maxwellTransverseNuclearVector L i x) z

theorem maxwell_transverse_dirac_det_eq {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (z : ℂ) :
    maxwellTransverseDiracDet hm hL x z =
      SectorPlane.schurNuclearDet maxwellNuclearLeft
        (fun i => (-(Complex.I * z)) • maxwellTransverseDiracMap hm hL i x) := rfl

theorem maxwell_transverse_dirac_det_continuous {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    Continuous (maxwellTransverseDiracDet hm hL).uncurry := by
  have h := linear_nuclear_det_continuous maxwellNuclearLeft
    (maxwellTransverseDiracMap hm hL) (maxwell_transverse_dirac_map_summable hm hL)
  change Continuous (fun p : MaxwellCoefficientSpace × ℂ =>
    maxwellTransverseDiracDet hm hL p.1 p.2)
  simp only [maxwell_transverse_dirac_det_eq]
  have hc : Continuous (fun p : MaxwellCoefficientSpace × ℂ =>
      (p.1, -(Complex.I * p.2))) :=
    continuous_fst.prodMk ((continuous_const.mul continuous_snd).neg)
  simpa only [Function.comp_def] using h.comp hc

theorem maxwell_transverse_dirac_det_entire {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (x : MaxwellCoefficientSpace) :
    Differentiable ℂ (maxwellTransverseDiracDet hm hL x) := by
  unfold maxwellTransverseDiracDet
  exact dirac_nuclear_det_differentiable hm maxwellMomentum maxwellNuclearLeft
    (fun i => maxwellTransverseNuclearVector L i x)
    (maxwell_transverse_nuclear_family_summable hL x)

theorem maxwell_transverse_dirac_det_bound {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (z : ℂ) :
    ‖maxwellTransverseDiracDet hm hL x z‖ ≤
      Real.exp ((∑' i, ‖maxwellNuclearLeft i‖ * ‖maxwellTransverseDiracMap hm hL i‖) *
        ‖z‖ * ‖x‖) := by
  have h := linear_nuclear_det_bound maxwellNuclearLeft (maxwellTransverseDiracMap hm hL)
    (maxwell_transverse_dirac_map_summable hm hL) x (-(Complex.I * z))
  simpa only [maxwell_transverse_dirac_det_eq, norm_neg, norm_mul,
    Complex.norm_I, one_mul] using h

def maxwellTransversePartition {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (z : ℂ) : ℂ :=
  ∫ ω, maxwellTransverseDiracDet hm hL (maxwellGaussianSeed L ω) z
    ∂maxwellGaussianMeasure

theorem maxwell_transverse_partition_integrable {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (z : ℂ) :
    Integrable (fun ω => maxwellTransverseDiracDet hm hL (maxwellGaussianSeed L ω) z)
      maxwellGaussianMeasure := by
  have hc : Continuous (fun x : MaxwellCoefficientSpace =>
      maxwellTransverseDiracDet hm hL x z) := by
    have h := (maxwell_transverse_dirac_det_continuous hm hL).comp
      (show Continuous (fun x : MaxwellCoefficientSpace => (x, z)) from
        continuous_id.prodMk continuous_const)
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
  have hmeas : AEStronglyMeasurable
      (fun ω : MaxwellGaussianSample =>
        maxwellTransverseDiracDet hm hL (maxwellGaussianSeed L ω) z)
      maxwellGaussianMeasure := by
    exact hc.comp_aestronglyMeasurable (maxwell_gaussian_seed_aestronglyMeasurable hL)
  apply (maxwell_gaussian_seed_exponential_norm hL
    ((∑' i, ‖maxwellNuclearLeft i‖ * ‖maxwellTransverseDiracMap hm hL i‖) * ‖z‖)).mono'
  · exact hmeas
  · exact Eventually.of_forall fun ω =>
      maxwell_transverse_dirac_det_bound hm hL (maxwellGaussianSeed L ω) z

/-- Entire dependence for the actual coordinate-law average of the
ordinary nuclear determinant with both physical Poisson factors. -/
theorem maxwell_transverse_partition_entire {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    Differentiable ℂ (maxwellTransversePartition hm hL) :=
  random_entire_average_of_exponential_norm (maxwellGaussianSeed L)
    (maxwell_gaussian_seed_aestronglyMeasurable hL)
    (maxwell_gaussian_seed_exponential_norm hL)
    (maxwellTransverseDiracDet hm hL)
    (maxwell_transverse_dirac_det_continuous hm hL)
    (maxwell_transverse_dirac_det_entire hm hL)
    (tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (maxwell_transverse_dirac_det_bound hm hL)

theorem maxwell_transverse_partition_zero {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    maxwellTransversePartition hm hL 0 = 1 := by
  simp only [maxwellTransversePartition, maxwellTransverseDiracDet, dirac_nuclear_det_zero]
  simp


theorem maxwell_transverse_dirac_det_im_zero {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (e : ℝ) :
    (maxwellTransverseDiracDet hm hL x (e : ℂ)).im = 0 :=
  dirac_nuclear_det_im_zero hm maxwellMomentum maxwellNuclearLeft
    (fun i => maxwellTransverseNuclearVector L i x)
    (maxwell_transverse_nuclear_family_summable hL x)
    (maxwell_transverse_interaction_symmetric hL x)
    (maxwell_transverse_interaction_chirality hL x) e

theorem maxwell_transverse_partition_im_zero {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (e : ℝ) : (maxwellTransversePartition hm hL (e : ℂ)).im = 0 := by
  unfold maxwellTransversePartition
  have him := integral_im (maxwell_transverse_partition_integrable hm hL (e : ℂ))
  simp only [RCLike.im_to_complex] at him
  rw [← him]
  simp only [maxwell_transverse_dirac_det_im_zero, integral_zero]

/-- The ordinary relative partition is strictly positive at every real
charge under the constructed infinite product Gaussian Maxwell law. -/
theorem maxwell_transverse_partition_re_pos {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (e : ℝ) : 0 < (maxwellTransversePartition hm hL (e : ℂ)).re := by
  have hi := maxwell_transverse_partition_integrable hm hL (e : ℂ)
  have hp (ω : MaxwellGaussianSample) :
      0 < (maxwellTransverseDiracDet hm hL (maxwellGaussianSeed L ω) (e : ℂ)).re :=
    maxwell_transverse_dirac_det_re_pos hL hm (maxwellGaussianSeed L ω) e
  unfold maxwellTransversePartition
  have hre := integral_re hi
  simp only [RCLike.re_to_complex] at hre
  rw [← hre]
  apply (integral_pos_iff_support_of_nonneg (fun ω => (hp ω).le) hi.re).mpr
  have hs : Function.support
      (fun ω => (maxwellTransverseDiracDet hm hL (maxwellGaussianSeed L ω) (e : ℂ)).re) =
      Set.univ := by
    ext ω
    change (maxwellTransverseDiracDet hm hL (maxwellGaussianSeed L ω) (e : ℂ)).re ≠ 0 ↔ True
    exact iff_true_intro (ne_of_gt (hp ω))
  rw [hs, measure_univ]
  exact zero_lt_one

theorem maxwell_transverse_partition_ne_zero {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (e : ℝ) : maxwellTransversePartition hm hL (e : ℂ) ≠ 0 := by
  intro h
  have hp := maxwell_transverse_partition_re_pos hm hL e
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl 0 hp

end UV.ExpandedFredholm
