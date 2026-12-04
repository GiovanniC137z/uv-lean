import UV.CompletionDiracMaxwellPhotonMarks
import UV.CompletionDiracMaxwellDerivatives

/-! Analytic averaging with fixed external Fourier photons.

The observable is the actual finite product under the same ordinary
Maxwell law as the determinant. Its transverse readout representation
gives a polynomial norm bound, absorbed into one additional linear
exponential moment. The same bound applies to all finite determinant
cutoffs. No product of independent photon and determinant expectations
is used, and positivity is asserted only for the unmarked denominator.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology NNReal

namespace UV.ExpandedFredholm

section WeightedAverage

variable {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω] {ν : Measure Ω}

/-- Cauchy's estimate and dominated differentiation with a fixed
observable drawn from the same sample. Weighted exponential moments
replace an independence hypothesis. -/
theorem weighted_random_entire_average_of_exponential_norm
    (X : Ω → E) (hX : AEStronglyMeasurable X ν)
    (W : Ω → ℂ) (hW : AEStronglyMeasurable W ν)
    (hexp : ∀ a : ℝ, Integrable (fun ω => ‖W ω‖ * Real.exp (a * ‖X ω‖)) ν)
    (F : E → ℂ → ℂ) (hcont : Continuous F.uncurry)
    (hent : ∀ x, Differentiable ℂ (F x)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x z, ‖F x z‖ ≤ Real.exp (C * ‖z‖ * ‖x‖)) :
    Differentiable ℂ (fun z : ℂ => ∫ ω, F (X ω) z * W ω ∂ν) := by
  borelize E
  have hm (z : ℂ) : AEStronglyMeasurable (fun ω => F (X ω) z) ν :=
    (hcont.comp (continuous_id.prodMk continuous_const)).comp_aestronglyMeasurable hX
  have hd (z : ℂ) : AEStronglyMeasurable (fun ω => deriv (F (X ω)) z) ν :=
    (((measurable_deriv_with_param hcont).comp
      (measurable_id.prodMk measurable_const)).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  have hI (z : ℂ) : Integrable (fun ω => F (X ω) z * W ω) ν := by
    apply (hexp (C * ‖z‖)).mono' ((hm z).mul hW)
    exact Eventually.of_forall fun ω => by
      change ‖F (X ω) z * W ω‖ ≤ _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hb (X ω) z) (norm_nonneg (W ω))).trans_eq
        (mul_comm _ _)
  intro z₀
  let B : Ω → ℝ := fun ω => ‖W ω‖ * Real.exp (C * (‖z₀‖ + 2) * ‖X ω‖)
  have hB : Integrable B ν := hexp (C * (‖z₀‖ + 2))
  have hder (ω : Ω) (z : ℂ) (hz : z ∈ ball z₀ 1) :
      ‖deriv (F (X ω)) z * W ω‖ ≤ B ω := by
    have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hz' : ‖z - z₀‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hz
      have hn := norm_add_le (z - z₀) z₀
      rw [sub_add_cancel] at hn
      linarith
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (f := F (X ω)) (c := z) (R := 1)
      (C := Real.exp (C * (‖z₀‖ + 2) * ‖X ω‖)) zero_lt_one
      (hent (X ω)).diffContOnCl (fun w hw => by
        have hw' : ‖w - z‖ = 1 := by simpa only [mem_sphere, dist_eq_norm] using hw
        have hwn : ‖w‖ ≤ ‖z₀‖ + 2 := by
          have hn := norm_add_le (w - z) z
          rw [sub_add_cancel] at hn
          linarith
        exact (hb (X ω) w).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwn hC)
            (norm_nonneg (X ω)))))
    rw [div_one] at h
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg (W ω))).trans_eq (mul_comm _ _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := fun z ω => F (X ω) z * W ω)
    (F' := fun z ω => deriv (F (X ω)) z * W ω)
    (x₀ := z₀) (ε := 1) (bound := B) zero_lt_one
    (Eventually.of_forall fun z => (hm z).mul hW) (hI z₀) ((hd z₀).mul hW)
    (Eventually.of_forall hder) hB
    (Eventually.of_forall fun ω z _ => (hent (X ω) z).hasDerivAt.mul_const (W ω))).2.differentiableAt

end WeightedAverage

section PhotonMoments

variable {β : Type*} [Fintype β]

def maxwellPhotonWordReadout (L : ℝ) (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (x : MaxwellCoefficientSpace) : ℂ :=
  ∏ b, maxwellTransverseCoefficientMap L (p b) (μ b) x

def maxwellPhotonWordNormBudget (L : ℝ) (p : β → MaxwellMomentum) (μ : β → Fin 4) : ℝ :=
  ∏ b, ‖maxwellTransverseCoefficientMap L (p b) (μ b)‖

theorem maxwell_photon_word_budget_nonneg (L : ℝ)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) : 0 ≤ maxwellPhotonWordNormBudget L p μ :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

theorem maxwell_photon_word_readout_continuous (L : ℝ)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) : Continuous (maxwellPhotonWordReadout L p μ) :=
  continuous_finset_prod _ fun b _ => (maxwellTransverseCoefficientMap L (p b) (μ b)).continuous

theorem maxwell_photon_word_readout_ae {L : ℝ} (hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) :
    (fun ω => maxwellPhotonWordReadout L p μ (maxwellGaussianSeed L ω))
      =ᵐ[maxwellGaussianMeasure] maxwellPhotonWord p μ := by
  filter_upwards [maxwell_gaussian_seed_transverse_coordinates hL] with ω hω
  simp only [maxwellPhotonWordReadout, maxwellPhotonWord, hω]

theorem maxwell_photon_word_aestronglyMeasurable {L : ℝ} (hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) :
    AEStronglyMeasurable (maxwellPhotonWord p μ) maxwellGaussianMeasure :=
  ((maxwell_photon_word_readout_continuous L p μ).comp_aestronglyMeasurable
    (maxwell_gaussian_seed_aestronglyMeasurable hL)).congr
      (maxwell_photon_word_readout_ae hL p μ)

theorem maxwell_photon_word_readout_bound (L : ℝ)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) (x : MaxwellCoefficientSpace) :
    ‖maxwellPhotonWordReadout L p μ x‖ ≤
      maxwellPhotonWordNormBudget L p μ * Real.exp ((Fintype.card β : ℝ) * ‖x‖) := by
  have hx : ‖x‖ ≤ Real.exp ‖x‖ := by linarith [Real.add_one_le_exp ‖x‖]
  calc
    _ = ∏ b, ‖maxwellTransverseCoefficientMap L (p b) (μ b) x‖ := by
      rw [maxwellPhotonWordReadout, norm_prod]
    _ ≤ ∏ b, ‖maxwellTransverseCoefficientMap L (p b) (μ b)‖ * Real.exp ‖x‖ := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro b _
      exact ((maxwellTransverseCoefficientMap L (p b) (μ b)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      rfl

theorem maxwell_photon_word_absolute_control {L : ℝ} (hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) :
    ∀ᵐ ω ∂maxwellGaussianMeasure, ‖maxwellPhotonWord p μ ω‖ ≤
      maxwellPhotonWordNormBudget L p μ *
        Real.exp ((Fintype.card β : ℝ) * maxwellGaussianAbsoluteControl L ω) := by
  filter_upwards [maxwell_photon_word_readout_ae hL p μ,
    maxwell_gaussian_seed_ae_norm_bound hL] with ω hω hnorm
  rw [← hω]
  exact (maxwell_photon_word_readout_bound L p μ (maxwellGaussianSeed L ω)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)))
      (maxwell_photon_word_budget_nonneg L p μ))

/-- All exponential moments needed for averaging are proved for the
actual photon product and any full or finite seed below the common
absolute Gaussian coordinate sum. -/
theorem maxwell_photon_weighted_exponential_integrable {L : ℝ} (hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (X : MaxwellGaussianSample → MaxwellCoefficientSpace)
    (hX : AEStronglyMeasurable X maxwellGaussianMeasure)
    (hXnorm : ∀ᵐ ω ∂maxwellGaussianMeasure, ‖X ω‖ ≤ maxwellGaussianAbsoluteControl L ω)
    (a : ℝ) :
    Integrable (fun ω => ‖maxwellPhotonWord p μ ω‖ * Real.exp (a * ‖X ω‖))
      maxwellGaussianMeasure := by
  apply ((maxwell_gaussian_absolute_control_exponential hL
      ((Fintype.card β : ℝ) + |a|)).const_mul (maxwellPhotonWordNormBudget L p μ)).mono'
  · exact (maxwell_photon_word_aestronglyMeasurable hL p μ).norm.mul
      (Real.continuous_exp.comp_aestronglyMeasurable (hX.norm.const_mul a))
  · filter_upwards [maxwell_photon_word_absolute_control hL p μ, hXnorm] with ω hW hω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    have he : a * ‖X ω‖ ≤ |a| * maxwellGaussianAbsoluteControl L ω :=
      (mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hω (abs_nonneg a))
    calc
      _ ≤ (maxwellPhotonWordNormBudget L p μ *
          Real.exp ((Fintype.card β : ℝ) * maxwellGaussianAbsoluteControl L ω)) *
          Real.exp (|a| * maxwellGaussianAbsoluteControl L ω) :=
        mul_le_mul hW (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
          (mul_nonneg (maxwell_photon_word_budget_nonneg L p μ) (Real.exp_pos _).le)
      _ = _ := by rw [mul_assoc, ← Real.exp_add, ← add_mul]

end PhotonMoments

section MarkedSources

variable {β : Type*} [Fintype β]

def maxwellDiracPhotonPartition {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) (z : ℂ) : ℂ :=
  ∫ ω, maxwellTransverseDiracDet hm hL (maxwellGaussianSeed L ω) z *
    maxwellPhotonWord p μ ω ∂maxwellGaussianMeasure

def maxwellDiracPhotonCutoffPartition {m L : ℝ} (hm : 0 < m) (_hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ) : ℂ :=
  ∫ ω, maxwellDiracCutoffDet hm L (maxwellGaussianSeed L ω) s z *
    maxwellPhotonWord p μ ω ∂maxwellGaussianMeasure

def maxwellDiracPhotonJointPartition {m L : ℝ} (hm : 0 < m) (_hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (su : Finset (MaxwellMomentum × Fin 4) × Finset MaxwellGaussianIndex) (z : ℂ) : ℂ :=
  ∫ ω, maxwellDiracCutoffDet hm L (maxwellGaussianSeedFinite L su.2 ω) su.1 z *
    maxwellPhotonWord p μ ω ∂maxwellGaussianMeasure

/-- Both the determinant and the marked observable are evaluated on
the same explicitly enlarged finite photon regulator. -/
def maxwellDiracPhotonCompatiblePartition {m L : ℝ} (hm : 0 < m) (_hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ) : ℂ :=
  let X := maxwellGaussianSeedFinite L (maxwellRawModeCutoff (maxwellMarkedPhotonModes s p))
  ∫ ω, maxwellDiracCutoffDet hm L (X ω) s z *
    maxwellPhotonWordReadout L p μ (X ω) ∂maxwellGaussianMeasure

theorem maxwell_dirac_photon_compatible_eq_cutoff {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) (s : Finset (MaxwellMomentum × Fin 4)) :
    maxwellDiracPhotonCompatiblePartition hm hL p μ s =
      maxwellDiracPhotonCutoffPartition hm hL p μ s := by
  funext z
  apply integral_congr_ae
  filter_upwards [maxwell_marked_compatible_source_ae_eq hm hL s p μ] with ω hω
  exact hω z

def maxwellDiracPhotonCompatibleDenominator {m L : ℝ} (hm : 0 < m) (_hL : 0 < L)
    (p : β → MaxwellMomentum) (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ) : ℂ :=
  ∫ ω, maxwellDiracCutoffDet hm L
    (maxwellGaussianSeedFinite L (maxwellRawModeCutoff (maxwellMarkedPhotonModes s p)) ω)
    s z ∂maxwellGaussianMeasure

theorem maxwell_dirac_photon_compatible_denominator_eq {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum)
    (s : Finset (MaxwellMomentum × Fin 4)) :
    maxwellDiracPhotonCompatibleDenominator hm hL p s = maxwellDiracCutoffPartition hm hL s := by
  funext z
  apply integral_congr_ae
  filter_upwards [maxwell_compatible_photon_cutoff_det_ae_eq hm hL s
    (maxwellMarkedPhotonModes s p) (maxwell_marked_photon_modes_symmetric s p)
    (maxwell_marked_photon_modes_cover s p)] with ω hω
  exact hω z

/-- The finite analytic function is literally the previously derived
single-list Wick graph polynomial, at every complex charge. -/
theorem maxwell_dirac_photon_cutoff_graph_eq [DecidableEq β] {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (s : Finset (MaxwellMomentum × Fin 4)) :
    maxwellDiracPhotonCutoffPartition hm hL p μ s =
      fun z => maxwellDiracMarkedFiniteGraphSum m L s z p μ := by
  funext z
  exact (maxwell_dirac_marked_finite_graph_identity hm hL s z p μ).2

def maxwellPhotonDiscMajorant {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) (R : ℝ) (ω : MaxwellGaussianSample) : ℝ :=
  maxwellPhotonWordNormBudget L p μ *
    Real.exp (((Fintype.card β : ℝ) + maxwellDiracNuclearNormBound hm hL * R) *
      maxwellGaussianAbsoluteControl L ω)

def maxwellPhotonDiscBound {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) (R : ℝ) : ℝ :=
  ∫ ω, maxwellPhotonDiscMajorant hm hL p μ R ω ∂maxwellGaussianMeasure

theorem maxwell_photon_disc_majorant_integrable {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) (R : ℝ) :
    Integrable (maxwellPhotonDiscMajorant hm hL p μ R) maxwellGaussianMeasure :=
  (maxwell_gaussian_absolute_control_exponential hL
    ((Fintype.card β : ℝ) + maxwellDiracNuclearNormBound hm hL * R)).const_mul _

theorem maxwell_photon_disc_majorant_nonneg {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) (R : ℝ) (ω : MaxwellGaussianSample) :
    0 ≤ maxwellPhotonDiscMajorant hm hL p μ R ω :=
  mul_nonneg (maxwell_photon_word_budget_nonneg L p μ) (Real.exp_pos _).le

theorem maxwell_photon_disc_bound_nonneg {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) (R : ℝ) :
    0 ≤ maxwellPhotonDiscBound hm hL p μ R :=
  integral_nonneg (maxwell_photon_disc_majorant_nonneg hm hL p μ R)

theorem maxwell_photon_product_majorant {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (p : β → MaxwellMomentum) (μ : β → Fin 4) (R : ℝ)
    (D : MaxwellGaussianSample → ℂ)
    (hD : ∀ᵐ ω ∂maxwellGaussianMeasure, ‖D ω‖ ≤
      Real.exp (maxwellDiracNuclearNormBound hm hL * R * maxwellGaussianAbsoluteControl L ω)) :
    ∀ᵐ ω ∂maxwellGaussianMeasure, ‖D ω * maxwellPhotonWord p μ ω‖ ≤
      maxwellPhotonDiscMajorant hm hL p μ R ω := by
  filter_upwards [hD, maxwell_photon_word_absolute_control hL p μ] with ω hDω hW
  rw [norm_mul]
  calc
    _ ≤ Real.exp (maxwellDiracNuclearNormBound hm hL * R * maxwellGaussianAbsoluteControl L ω) *
        (maxwellPhotonWordNormBudget L p μ *
          Real.exp ((Fintype.card β : ℝ) * maxwellGaussianAbsoluteControl L ω)) :=
      mul_le_mul hDω hW (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      unfold maxwellPhotonDiscMajorant
      congr 2
      ring

theorem maxwell_photon_random_cutoff_majorant {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (X : MaxwellGaussianSample → MaxwellCoefficientSpace)
    (hX : ∀ᵐ ω ∂maxwellGaussianMeasure, ‖X ω‖ ≤ maxwellGaussianAbsoluteControl L ω)
    (s : Finset (MaxwellMomentum × Fin 4)) (R : ℝ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ∀ᵐ ω ∂maxwellGaussianMeasure,
      ‖maxwellDiracCutoffDet hm L (X ω) s z * maxwellPhotonWord p μ ω‖ ≤
        maxwellPhotonDiscMajorant hm hL p μ R ω := by
  apply maxwell_photon_product_majorant hm hL p μ R
  filter_upwards [hX] with ω hω
  apply (maxwell_dirac_cutoff_bound hm hL (X ω) s z).trans
  apply Real.exp_le_exp.mpr
  have hC := maxwell_dirac_nuclear_norm_bound_nonneg hm hL
  exact (mul_le_mul_of_nonneg_left hω (mul_nonneg hC (norm_nonneg z))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hC)
      (maxwell_gaussian_absolute_control_nonneg L ω))

theorem maxwell_dirac_photon_random_cutoff_integrable {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (X : MaxwellGaussianSample → MaxwellCoefficientSpace)
    (hX : AEStronglyMeasurable X maxwellGaussianMeasure)
    (hXnorm : ∀ᵐ ω ∂maxwellGaussianMeasure, ‖X ω‖ ≤ maxwellGaussianAbsoluteControl L ω)
    (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ) :
    Integrable (fun ω => maxwellDiracCutoffDet hm L (X ω) s z * maxwellPhotonWord p μ ω)
      maxwellGaussianMeasure :=
  (maxwell_photon_disc_majorant_integrable hm hL p μ ‖z‖).mono'
    (((maxwell_dirac_cutoff_continuous hm hL s z).comp_aestronglyMeasurable hX).mul
      (maxwell_photon_word_aestronglyMeasurable hL p μ))
    (maxwell_photon_random_cutoff_majorant hm hL p μ X hXnorm s ‖z‖ z le_rfl)

theorem maxwell_dirac_photon_partition_entire {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4) :
    Differentiable ℂ (maxwellDiracPhotonPartition hm hL p μ) :=
  weighted_random_entire_average_of_exponential_norm
    (maxwellGaussianSeed L) (maxwell_gaussian_seed_aestronglyMeasurable hL)
    (maxwellPhotonWord p μ) (maxwell_photon_word_aestronglyMeasurable hL p μ)
    (maxwell_photon_weighted_exponential_integrable hL p μ (maxwellGaussianSeed L)
      (maxwell_gaussian_seed_aestronglyMeasurable hL) (maxwell_gaussian_seed_ae_norm_bound hL))
    (maxwellTransverseDiracDet hm hL) (maxwell_transverse_dirac_det_continuous hm hL)
    (maxwell_transverse_dirac_det_entire hm hL)
    (maxwell_dirac_nuclear_norm_bound_nonneg hm hL) (maxwell_transverse_dirac_det_bound hm hL)

theorem maxwell_dirac_photon_random_cutoff_entire {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (X : MaxwellGaussianSample → MaxwellCoefficientSpace)
    (hX : AEStronglyMeasurable X maxwellGaussianMeasure)
    (hXnorm : ∀ᵐ ω ∂maxwellGaussianMeasure, ‖X ω‖ ≤ maxwellGaussianAbsoluteControl L ω)
    (s : Finset (MaxwellMomentum × Fin 4)) :
    Differentiable ℂ (fun z => ∫ ω,
      maxwellDiracCutoffDet hm L (X ω) s z * maxwellPhotonWord p μ ω ∂maxwellGaussianMeasure) :=
  weighted_random_entire_average_of_exponential_norm X hX
    (maxwellPhotonWord p μ) (maxwell_photon_word_aestronglyMeasurable hL p μ)
    (maxwell_photon_weighted_exponential_integrable hL p μ X hX hXnorm)
    (fun x z => maxwellDiracCutoffDet hm L x s z)
    (maxwell_dirac_cutoff_joint_continuous hm hL s)
    (fun x => maxwell_dirac_cutoff_entire hm L x s)
    (maxwell_dirac_nuclear_norm_bound_nonneg hm hL) (maxwell_dirac_cutoff_bound hm hL · s)

theorem maxwell_dirac_photon_cutoff_partition_entire {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (s : Finset (MaxwellMomentum × Fin 4)) :
    Differentiable ℂ (maxwellDiracPhotonCutoffPartition hm hL p μ s) :=
  maxwell_dirac_photon_random_cutoff_entire hm hL p μ (maxwellGaussianSeed L)
    (maxwell_gaussian_seed_aestronglyMeasurable hL) (maxwell_gaussian_seed_ae_norm_bound hL) s

theorem maxwell_dirac_photon_joint_partition_entire {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (su : Finset (MaxwellMomentum × Fin 4) × Finset MaxwellGaussianIndex) :
    Differentiable ℂ (maxwellDiracPhotonJointPartition hm hL p μ su) := by
  apply maxwell_dirac_photon_random_cutoff_entire hm hL p μ (maxwellGaussianSeedFinite L su.2)
    (maxwell_gaussian_seed_finite_continuous L su.2).stronglyMeasurable.aestronglyMeasurable
  filter_upwards [maxwell_gaussian_seed_ae_summable hL] with ω hω
  exact maxwell_gaussian_seed_finite_norm_bound L ω hω su.2

end MarkedSources

section MarkedLimits

variable {β : Type*} [Fintype β]

theorem maxwell_dirac_photon_partition_integrable {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4) (z : ℂ) :
    Integrable (fun ω => maxwellTransverseDiracDet hm hL (maxwellGaussianSeed L ω) z *
      maxwellPhotonWord p μ ω) maxwellGaussianMeasure := by
  have hc : Continuous (fun x : MaxwellCoefficientSpace => maxwellTransverseDiracDet hm hL x z) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (maxwell_transverse_dirac_det_continuous hm hL).comp
        (continuous_id.prodMk continuous_const : Continuous (fun x : MaxwellCoefficientSpace => (x, z)))
  apply (maxwell_photon_weighted_exponential_integrable hL p μ (maxwellGaussianSeed L)
    (maxwell_gaussian_seed_aestronglyMeasurable hL) (maxwell_gaussian_seed_ae_norm_bound hL)
    (maxwellDiracNuclearNormBound hm hL * ‖z‖)).mono'
  · exact (hc.comp_aestronglyMeasurable (maxwell_gaussian_seed_aestronglyMeasurable hL)).mul
      (maxwell_photon_word_aestronglyMeasurable hL p μ)
  · exact Eventually.of_forall fun ω => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right
        (maxwell_transverse_dirac_det_bound hm hL (maxwellGaussianSeed L ω) z)
        (norm_nonneg (maxwellPhotonWord p μ ω))).trans_eq (mul_comm _ _)

theorem maxwell_dirac_photon_random_cutoff_disc_bound {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (X : MaxwellGaussianSample → MaxwellCoefficientSpace)
    (hX : ∀ᵐ ω ∂maxwellGaussianMeasure, ‖X ω‖ ≤ maxwellGaussianAbsoluteControl L ω)
    (s : Finset (MaxwellMomentum × Fin 4)) (R : ℝ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖∫ ω, maxwellDiracCutoffDet hm L (X ω) s z * maxwellPhotonWord p μ ω
        ∂maxwellGaussianMeasure‖ ≤ maxwellPhotonDiscBound hm hL p μ R :=
  norm_integral_le_of_norm_le (maxwell_photon_disc_majorant_integrable hm hL p μ R)
    (maxwell_photon_random_cutoff_majorant hm hL p μ X hX s R z hz)

theorem maxwell_dirac_photon_cutoff_disc_bound {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (s : Finset (MaxwellMomentum × Fin 4)) (R : ℝ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖maxwellDiracPhotonCutoffPartition hm hL p μ s z‖ ≤ maxwellPhotonDiscBound hm hL p μ R :=
  maxwell_dirac_photon_random_cutoff_disc_bound hm hL p μ (maxwellGaussianSeed L)
    (maxwell_gaussian_seed_ae_norm_bound hL) s R z hz

theorem maxwell_dirac_photon_joint_disc_bound {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (su : Finset (MaxwellMomentum × Fin 4) × Finset MaxwellGaussianIndex)
    (R : ℝ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖maxwellDiracPhotonJointPartition hm hL p μ su z‖ ≤ maxwellPhotonDiscBound hm hL p μ R := by
  apply maxwell_dirac_photon_random_cutoff_disc_bound hm hL p μ (maxwellGaussianSeedFinite L su.2)
    _ su.1 R z hz
  filter_upwards [maxwell_gaussian_seed_ae_summable hL] with ω hω
  exact maxwell_gaussian_seed_finite_norm_bound L ω hω su.2

theorem maxwell_dirac_photon_cutoff_expectation_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4) (z : ℂ) :
    Tendsto (fun s => maxwellDiracPhotonCutoffPartition hm hL p μ s z) atTop
      (𝓝 (maxwellDiracPhotonPartition hm hL p μ z)) := by
  apply tendsto_integral_filter_of_dominated_convergence (maxwellPhotonDiscMajorant hm hL p μ ‖z‖)
  · exact Eventually.of_forall fun s =>
      ((maxwell_dirac_cutoff_continuous hm hL s z).comp_aestronglyMeasurable
        (maxwell_gaussian_seed_aestronglyMeasurable hL)).mul
        (maxwell_photon_word_aestronglyMeasurable hL p μ)
  · exact Eventually.of_forall fun s =>
      maxwell_photon_random_cutoff_majorant hm hL p μ (maxwellGaussianSeed L)
        (maxwell_gaussian_seed_ae_norm_bound hL) s ‖z‖ z le_rfl
  · exact maxwell_photon_disc_majorant_integrable hm hL p μ ‖z‖
  · exact Eventually.of_forall fun ω =>
      (maxwell_dirac_cutoff_tendsto hm hL (maxwellGaussianSeed L ω) z).mul_const
        (maxwellPhotonWord p μ ω)

theorem maxwell_dirac_photon_joint_expectation_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4) (z : ℂ) :
    Tendsto (fun su => maxwellDiracPhotonJointPartition hm hL p μ su z) atTop
      (𝓝 (maxwellDiracPhotonPartition hm hL p μ z)) := by
  apply tendsto_integral_filter_of_dominated_convergence (maxwellPhotonDiscMajorant hm hL p μ ‖z‖)
  · exact Eventually.of_forall fun su =>
      (((maxwell_dirac_cutoff_continuous hm hL su.1 z).comp
        (maxwell_gaussian_seed_finite_continuous L su.2)).stronglyMeasurable.aestronglyMeasurable).mul
        (maxwell_photon_word_aestronglyMeasurable hL p μ)
  · apply Eventually.of_forall
    intro su
    apply maxwell_photon_random_cutoff_majorant hm hL p μ (maxwellGaussianSeedFinite L su.2)
      _ su.1 ‖z‖ z le_rfl
    filter_upwards [maxwell_gaussian_seed_ae_summable hL] with ω hω
    exact maxwell_gaussian_seed_finite_norm_bound L ω hω su.2
  · exact maxwell_photon_disc_majorant_integrable hm hL p μ ‖z‖
  · filter_upwards [maxwell_dirac_joint_cutoff_ae_tendsto hm hL z] with ω hω
    exact hω.mul_const (maxwellPhotonWord p μ ω)

theorem maxwell_dirac_photon_cutoff_locally_uniform {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4) :
    TendstoLocallyUniformlyOn (maxwellDiracPhotonCutoffPartition hm hL p μ)
      (maxwellDiracPhotonPartition hm hL p μ) atTop univ :=
  entire_family_locally_uniform_of_disc_bound _ _
    (maxwell_dirac_photon_cutoff_partition_entire hm hL p μ)
    (maxwellPhotonDiscBound hm hL p μ) (maxwell_photon_disc_bound_nonneg hm hL p μ)
    (maxwell_dirac_photon_cutoff_disc_bound hm hL p μ)
    (maxwell_dirac_photon_cutoff_expectation_tendsto hm hL p μ)

theorem maxwell_dirac_photon_joint_locally_uniform {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4) :
    TendstoLocallyUniformlyOn (maxwellDiracPhotonJointPartition hm hL p μ)
      (maxwellDiracPhotonPartition hm hL p μ) atTop univ :=
  entire_family_locally_uniform_of_disc_bound _ _
    (maxwell_dirac_photon_joint_partition_entire hm hL p μ)
    (maxwellPhotonDiscBound hm hL p μ) (maxwell_photon_disc_bound_nonneg hm hL p μ)
    (maxwell_dirac_photon_joint_disc_bound hm hL p μ)
    (maxwell_dirac_photon_joint_expectation_tendsto hm hL p μ)

/-- The enlarged compatible photon regulator transports both the
observable and the determinant to the same locally uniform limit. -/
theorem maxwell_dirac_photon_compatible_locally_uniform {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4) :
    TendstoLocallyUniformlyOn (maxwellDiracPhotonCompatiblePartition hm hL p μ)
      (maxwellDiracPhotonPartition hm hL p μ) atTop univ := by
  have he : maxwellDiracPhotonCompatiblePartition hm hL p μ =
      maxwellDiracPhotonCutoffPartition hm hL p μ := by
    funext s
    exact maxwell_dirac_photon_compatible_eq_cutoff hm hL p μ s
  rw [he]
  exact maxwell_dirac_photon_cutoff_locally_uniform hm hL p μ

theorem maxwell_dirac_photon_cutoff_derivatives_locally_uniform {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4) (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s => iteratedDeriv n (maxwellDiracPhotonCutoffPartition hm hL p μ s))
      (iteratedDeriv n (maxwellDiracPhotonPartition hm hL p μ)) atTop univ :=
  entire_family_iterated_deriv_locally_uniform _ _
    (maxwell_dirac_photon_cutoff_partition_entire hm hL p μ)
    (maxwell_dirac_photon_cutoff_locally_uniform hm hL p μ) n

theorem maxwell_dirac_photon_joint_derivatives_locally_uniform {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4) (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun su => iteratedDeriv n (maxwellDiracPhotonJointPartition hm hL p μ su))
      (iteratedDeriv n (maxwellDiracPhotonPartition hm hL p μ)) atTop univ :=
  entire_family_iterated_deriv_locally_uniform _ _
    (maxwell_dirac_photon_joint_partition_entire hm hL p μ)
    (maxwell_dirac_photon_joint_locally_uniform hm hL p μ) n

theorem maxwell_dirac_photon_compatible_derivatives_locally_uniform {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4) (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s => iteratedDeriv n (maxwellDiracPhotonCompatiblePartition hm hL p μ s))
      (iteratedDeriv n (maxwellDiracPhotonPartition hm hL p μ)) atTop univ := by
  simp only [maxwell_dirac_photon_compatible_eq_cutoff]
  exact maxwell_dirac_photon_cutoff_derivatives_locally_uniform hm hL p μ n

theorem maxwell_dirac_photon_taylor_coefficients_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4) (n : ℕ) :
    Tendsto (fun s => iteratedDeriv n (maxwellDiracPhotonCutoffPartition hm hL p μ s) 0 /
      (n.factorial : ℂ)) atTop
      (𝓝 (iteratedDeriv n (maxwellDiracPhotonPartition hm hL p μ) 0 / (n.factorial : ℂ))) :=
  ((maxwell_dirac_photon_cutoff_derivatives_locally_uniform hm hL p μ n).tendsto_at
    (mem_univ (0 : ℂ))).div_const _

/-- Normalization uses the same unmarked zero-source partition. The
marked numerator need not be positive or nonzero. -/
theorem maxwell_dirac_photon_normalized_derivatives_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (n : ℕ) (e : ℝ) :
    Tendsto (fun s => iteratedDeriv n (maxwellDiracPhotonCutoffPartition hm hL p μ s) (e : ℂ) /
      maxwellDiracCutoffPartition hm hL s (e : ℂ)) atTop
      (𝓝 (iteratedDeriv n (maxwellDiracPhotonPartition hm hL p μ) (e : ℂ) /
        maxwellTransversePartition hm hL (e : ℂ))) :=
  ((maxwell_dirac_photon_cutoff_derivatives_locally_uniform hm hL p μ n).tendsto_at
    (mem_univ (e : ℂ))).div
      ((maxwell_dirac_cutoff_partition_locally_uniform hm hL).tendsto_at (mem_univ (e : ℂ)))
      (maxwell_transverse_partition_ne_zero hm hL e)

/-- The numerator and denominator here use exactly the same enlarged
finite photon cutoff. All fixed photon moments are normalized once by
the unmarked partition on that regulator. -/
theorem maxwell_dirac_photon_compatible_normalized_derivatives_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (n : ℕ) (e : ℝ) :
    Tendsto (fun s =>
      iteratedDeriv n (maxwellDiracPhotonCompatiblePartition hm hL p μ s) (e : ℂ) /
        maxwellDiracPhotonCompatibleDenominator hm hL p s (e : ℂ)) atTop
      (𝓝 (iteratedDeriv n (maxwellDiracPhotonPartition hm hL p μ) (e : ℂ) /
        maxwellTransversePartition hm hL (e : ℂ))) := by
  simp only [maxwell_dirac_photon_compatible_eq_cutoff, maxwell_dirac_photon_compatible_denominator_eq]
  exact maxwell_dirac_photon_normalized_derivatives_tendsto hm hL p μ n e

end MarkedLimits

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Photon-marked analytic audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.weighted_random_entire_average_of_exponential_norm,
    `UV.ExpandedFredholm.maxwell_photon_word_readout_ae,
    `UV.ExpandedFredholm.maxwell_photon_word_absolute_control,
    `UV.ExpandedFredholm.maxwell_photon_weighted_exponential_integrable,
    `UV.ExpandedFredholm.maxwell_dirac_photon_partition_integrable,
    `UV.ExpandedFredholm.maxwell_dirac_photon_partition_entire,
    `UV.ExpandedFredholm.maxwell_dirac_photon_compatible_eq_cutoff,
    `UV.ExpandedFredholm.maxwell_dirac_photon_compatible_denominator_eq,
    `UV.ExpandedFredholm.maxwell_dirac_photon_cutoff_graph_eq,
    `UV.ExpandedFredholm.maxwell_dirac_photon_cutoff_locally_uniform,
    `UV.ExpandedFredholm.maxwell_dirac_photon_joint_locally_uniform,
    `UV.ExpandedFredholm.maxwell_dirac_photon_compatible_locally_uniform,
    `UV.ExpandedFredholm.maxwell_dirac_photon_cutoff_derivatives_locally_uniform,
    `UV.ExpandedFredholm.maxwell_dirac_photon_joint_derivatives_locally_uniform,
    `UV.ExpandedFredholm.maxwell_dirac_photon_compatible_derivatives_locally_uniform,
    `UV.ExpandedFredholm.maxwell_dirac_photon_taylor_coefficients_tendsto,
    `UV.ExpandedFredholm.maxwell_dirac_photon_normalized_derivatives_tendsto,
    `UV.ExpandedFredholm.maxwell_dirac_photon_compatible_normalized_derivatives_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing photon-marked analytic root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved photon-marked analytic axiom {dependency}"
  Lean.logInfo m!"Photon-marked analytic roots passed: {roots.size}"
  Lean.logInfo m!"Photon-marked analytic namespace audit passed: {names.length}"
  Lean.logInfo m!"Photon-marked analytic transitive axioms: {state.axioms.toList}"
