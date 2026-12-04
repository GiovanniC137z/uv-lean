import UV.CompletionDiracMaxwellJointCutoff
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Derivatives of the actual Maxwell cutoff partition functions.

The common bound on complex discs is derived from the existing Gaussian
exponential moment, uniformly in both finite cutoffs. Cauchy's estimate
gives a common derivative bound and hence equicontinuity on each compact
disc. Compact Ascoli converts the proved pointwise expectation limits to
locally uniform convergence. All coupling derivatives and factorial-scaled
Taylor coefficients then converge. No uniform determinant-tail hypothesis
or implication from pointwise convergence alone is used.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology NNReal

namespace UV.ExpandedFredholm

section EntireFamilies

variable {ι : Type*} {l : Filter ι}

/-- An entire family with a common bound on every complex disc is
locally equicontinuous. Together with pointwise convergence this gives
locally uniform convergence, by the compact Ascoli theorem. -/
theorem entire_family_locally_uniform_of_disc_bound
    (F : ι → ℂ → ℂ) (f : ℂ → ℂ)
    (hF : ∀ i, Differentiable ℂ (F i))
    (B : ℝ → ℝ) (hB : ∀ R, 0 ≤ B R)
    (hbound : ∀ i R z, ‖z‖ ≤ R → ‖F i z‖ ≤ B R)
    (hpoint : ∀ z, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f l univ := by
  have hdisc (R : ℝ) : TendstoUniformlyOn F f l (closedBall (0 : ℂ) R) := by
    let S := closedBall (0 : ℂ) R
    let M : ℝ≥0 := ⟨B (R + 1), hB (R + 1)⟩
    have hd (i : ι) (z : ℂ) (hz : z ∈ S) : ‖deriv (F i) z‖ ≤ B (R + 1) := by
      have hz' : ‖z‖ ≤ R := by simpa only [S, mem_closedBall, dist_zero_right] using hz
      have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (f := F i) (c := z) (R := 1) (C := B (R + 1)) zero_lt_one
        (hF i).diffContOnCl (fun w hw => by
          have hw' : ‖w - z‖ = 1 := by simpa only [mem_sphere, dist_eq_norm] using hw
          have hn := norm_add_le (w - z) z
          rw [sub_add_cancel] at hn
          apply hbound i (R + 1) w
          linarith)
      simpa only [div_one] using h
    have hlip (i : ι) : LipschitzOnWith M (F i) S := by
      apply (convex_closedBall (0 : ℂ) R).lipschitzOnWith_of_nnnorm_deriv_le
        (𝕜 := ℂ) (fun z _ => hF i z)
      intro z hz
      change ‖deriv (F i) z‖ ≤ B (R + 1)
      exact hd i z hz
    have heq : Equicontinuous (fun i => S.restrict (F i)) :=
      Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => (M : ℝ) * t)
        (by simpa using ((continuous_const (y := (M : ℝ))).mul continuous_id).tendsto (0 : ℝ))
        (fun i => S.restrict (F i))
        (fun x y i => (hlip i).to_restrict.dist_le_mul x y)
    letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) R)
    have hp : Tendsto (fun i => S.restrict (F i)) l (𝓝 (S.restrict f)) :=
      tendsto_pi_nhds.mpr fun z => hpoint z
    have hu := (heq.tendsto_uniformFun_iff_pi l (S.restrict f)).mpr hp
    have hu' : TendstoUniformly (fun i => S.restrict (F i)) (S.restrict f) l := by
      simpa using (UniformFun.tendsto_iff_tendstoUniformly.mp hu)
    exact tendstoUniformlyOn_iff_restrict.mpr hu'
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R, _, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  exact (hdisc R).mono hKR

/-- Iterated coupling derivatives preserve local uniform convergence
for entire approximants. -/
theorem entire_family_iterated_deriv_locally_uniform
    (F : ι → ℂ → ℂ) (f : ℂ → ℂ)
    (hF : ∀ i, Differentiable ℂ (F i))
    (h : TendstoLocallyUniformlyOn F f l univ) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv n (F i)) (iteratedDeriv n f) l univ := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    have hd : ∀ᶠ i in l, DifferentiableOn ℂ (iteratedDeriv n (F i)) univ :=
      Eventually.of_forall fun i =>
        ((show ContDiff ℂ (n + 1) (F i) from (hF i).contDiff).differentiable_iteratedDeriv' n).differentiableOn
    simpa only [iteratedDeriv_succ, Function.comp_def] using ih.deriv hd isOpen_univ

end EntireFamilies

def maxwellDiracNuclearNormBound {m L : ℝ} (hm : 0 < m) (hL : 0 < L) : ℝ :=
  ∑' i, ‖maxwellNuclearLeft i‖ * ‖maxwellTransverseDiracMap hm hL i‖

def maxwellGaussianAbsoluteControl (L : ℝ) (ω : MaxwellGaussianSample) : ℝ :=
  ∑' j, maxwellGaussianWeight L j * |ω j|

def maxwellDiracPartitionDiscBound {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (R : ℝ) : ℝ :=
  ∫ ω, Real.exp (maxwellDiracNuclearNormBound hm hL * R * maxwellGaussianAbsoluteControl L ω)
    ∂maxwellGaussianMeasure

theorem maxwell_dirac_nuclear_norm_bound_nonneg {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    0 ≤ maxwellDiracNuclearNormBound hm hL :=
  tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem maxwell_gaussian_absolute_control_nonneg (L : ℝ) (ω : MaxwellGaussianSample) :
    0 ≤ maxwellGaussianAbsoluteControl L ω :=
  tsum_nonneg fun _ => mul_nonneg (maxwell_poisson_pos _ _).le (abs_nonneg _)

theorem maxwell_gaussian_absolute_control_exponential {L : ℝ} (hL : 0 < L) (a : ℝ) :
    Integrable (fun ω => Real.exp (a * maxwellGaussianAbsoluteControl L ω)) maxwellGaussianMeasure :=
  maxwell_gaussian_weighted_absolute_exponential (maxwellGaussianWeight L)
    (fun _ => (maxwell_poisson_pos _ _).le) (maxwell_gaussian_weight_summable hL) a

theorem maxwell_dirac_partition_disc_bound_nonneg {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (R : ℝ) : 0 ≤ maxwellDiracPartitionDiscBound hm hL R :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem maxwell_gaussian_seed_finite_exponential_norm {L : ℝ} (hL : 0 < L)
    (u : Finset MaxwellGaussianIndex) (a : ℝ) :
    Integrable (fun ω => Real.exp (a * ‖maxwellGaussianSeedFinite L u ω‖))
      maxwellGaussianMeasure := by
  apply (maxwell_gaussian_absolute_control_exponential hL |a|).mono'
  · exact Real.continuous_exp.comp_aestronglyMeasurable
      (((maxwell_gaussian_seed_finite_continuous L u).stronglyMeasurable.aestronglyMeasurable).norm.const_mul a)
  · filter_upwards [maxwell_gaussian_seed_ae_summable hL] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (maxwell_gaussian_seed_finite_norm_bound L ω hω u) (abs_nonneg a))

theorem maxwell_dirac_cutoff_joint_continuous {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset (MaxwellMomentum × Fin 4)) :
    Continuous (fun p : MaxwellCoefficientSpace × ℂ => maxwellDiracCutoffDet hm L p.1 s p.2) := by
  have hc : Continuous (fun p : MaxwellCoefficientSpace × ℂ => maxwellDiracCutoffMatrix hm L p.1 s) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp_rw [maxwell_dirac_cutoff_matrix_apply hm hL]
    fun_prop
  exact (continuous_const.add ((continuous_const.mul continuous_snd).smul hc)).matrix_det

theorem maxwell_dirac_cutoff_entire {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset (MaxwellMomentum × Fin 4)) :
    Differentiable ℂ (maxwellDiracCutoffDet hm L x s) := by
  classical
  change Differentiable ℂ (fun z : ℂ => (1 + (Complex.I * z) • maxwellDiracCutoffMatrix hm L x s).det)
  simp only [Matrix.det_apply', Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem maxwell_dirac_random_cutoff_average_entire {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L)
    (X : MaxwellGaussianSample → MaxwellCoefficientSpace)
    (hX : AEStronglyMeasurable X maxwellGaussianMeasure)
    (hExp : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * ‖X ω‖)) maxwellGaussianMeasure)
    (s : Finset (MaxwellMomentum × Fin 4)) :
    Differentiable ℂ (fun z => ∫ ω, maxwellDiracCutoffDet hm L (X ω) s z ∂maxwellGaussianMeasure) :=
  random_entire_average_of_exponential_norm X hX hExp
    (fun x z => maxwellDiracCutoffDet hm L x s z)
    (maxwell_dirac_cutoff_joint_continuous hm hL s)
    (fun x => maxwell_dirac_cutoff_entire hm L x s)
    (maxwell_dirac_nuclear_norm_bound_nonneg hm hL)
    (fun x z => maxwell_dirac_cutoff_bound hm hL x s z)

theorem maxwell_dirac_random_cutoff_disc_bound {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L)
    (X : MaxwellGaussianSample → MaxwellCoefficientSpace)
    (hX : ∀ᵐ ω ∂maxwellGaussianMeasure, ‖X ω‖ ≤ maxwellGaussianAbsoluteControl L ω)
    (s : Finset (MaxwellMomentum × Fin 4)) (R : ℝ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖∫ ω, maxwellDiracCutoffDet hm L (X ω) s z ∂maxwellGaussianMeasure‖ ≤
      maxwellDiracPartitionDiscBound hm hL R := by
  apply norm_integral_le_of_norm_le
    (maxwell_gaussian_absolute_control_exponential hL (maxwellDiracNuclearNormBound hm hL * R))
  filter_upwards [hX] with ω hω
  apply (maxwell_dirac_cutoff_bound hm hL (X ω) s z).trans
  apply Real.exp_le_exp.mpr
  have hC := maxwell_dirac_nuclear_norm_bound_nonneg hm hL
  change maxwellDiracNuclearNormBound hm hL * ‖z‖ * ‖X ω‖ ≤ _
  exact (mul_le_mul_of_nonneg_left hω (mul_nonneg hC (norm_nonneg z))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hC)
      (maxwell_gaussian_absolute_control_nonneg L ω))

def maxwellDiracCutoffPartition {m L : ℝ} (hm : 0 < m) (_hL : 0 < L)
    (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ) : ℂ :=
  ∫ ω, maxwellDiracCutoffDet hm L (maxwellGaussianSeed L ω) s z ∂maxwellGaussianMeasure

def maxwellDiracJointCutoffPartition {m L : ℝ} (hm : 0 < m) (_hL : 0 < L)
    (su : Finset (MaxwellMomentum × Fin 4) × Finset MaxwellGaussianIndex) (z : ℂ) : ℂ :=
  ∫ ω, maxwellDiracCutoffDet hm L (maxwellGaussianSeedFinite L su.2 ω) su.1 z ∂maxwellGaussianMeasure

def maxwellDiracCompatibleCutoffPartition {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ) : ℂ :=
  maxwellDiracJointCutoffPartition hm hL
    (s, maxwellRawModeCutoff (maxwellCompatiblePhotonModes s)) z

/-- The concrete finite photon regulator retains every difference
appearing in the charged matrix. Consequently it gives the same entire
finite partition, including all its derivatives. -/
theorem maxwell_dirac_compatible_partition_eq_cutoff {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset (MaxwellMomentum × Fin 4)) :
    maxwellDiracCompatibleCutoffPartition hm hL s = maxwellDiracCutoffPartition hm hL s := by
  funext z
  apply integral_congr_ae
  filter_upwards [maxwell_compatible_photon_cutoff_det_ae_eq hm hL s
    (maxwellCompatiblePhotonModes s) (maxwell_compatible_photon_modes_symmetric s)
    (maxwell_compatible_photon_modes_cover s)] with ω hω
  exact hω z

theorem maxwell_dirac_cutoff_partition_entire {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset (MaxwellMomentum × Fin 4)) : Differentiable ℂ (maxwellDiracCutoffPartition hm hL s) :=
  maxwell_dirac_random_cutoff_average_entire hm hL (maxwellGaussianSeed L)
    (maxwell_gaussian_seed_aestronglyMeasurable hL) (maxwell_gaussian_seed_exponential_norm hL) s

theorem maxwell_dirac_joint_cutoff_partition_entire {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (su : Finset (MaxwellMomentum × Fin 4) × Finset MaxwellGaussianIndex) :
    Differentiable ℂ (maxwellDiracJointCutoffPartition hm hL su) :=
  maxwell_dirac_random_cutoff_average_entire hm hL (maxwellGaussianSeedFinite L su.2)
    (maxwell_gaussian_seed_finite_continuous L su.2).stronglyMeasurable.aestronglyMeasurable
    (maxwell_gaussian_seed_finite_exponential_norm hL su.2) su.1

theorem maxwell_dirac_cutoff_partition_disc_bound {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset (MaxwellMomentum × Fin 4)) (R : ℝ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖maxwellDiracCutoffPartition hm hL s z‖ ≤ maxwellDiracPartitionDiscBound hm hL R :=
  maxwell_dirac_random_cutoff_disc_bound hm hL (maxwellGaussianSeed L)
    (maxwell_gaussian_seed_ae_norm_bound hL) s R z hz

theorem maxwell_dirac_joint_cutoff_partition_disc_bound {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (su : Finset (MaxwellMomentum × Fin 4) × Finset MaxwellGaussianIndex)
    (R : ℝ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖maxwellDiracJointCutoffPartition hm hL su z‖ ≤ maxwellDiracPartitionDiscBound hm hL R := by
  apply maxwell_dirac_random_cutoff_disc_bound hm hL (maxwellGaussianSeedFinite L su.2) _ su.1 R z hz
  filter_upwards [maxwell_gaussian_seed_ae_summable hL] with ω hω
  exact maxwell_gaussian_seed_finite_norm_bound L ω hω su.2

/-- Local uniform convergence is derived for the actual carrier-cutoff
expectation from its common Gaussian moment bound. -/
theorem maxwell_dirac_cutoff_partition_locally_uniform {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    TendstoLocallyUniformlyOn (maxwellDiracCutoffPartition hm hL)
      (maxwellTransversePartition hm hL) atTop univ :=
  entire_family_locally_uniform_of_disc_bound _ _ (maxwell_dirac_cutoff_partition_entire hm hL)
    (maxwellDiracPartitionDiscBound hm hL) (maxwell_dirac_partition_disc_bound_nonneg hm hL)
    (maxwell_dirac_cutoff_partition_disc_bound hm hL) (maxwell_dirac_cutoff_expectation_tendsto hm hL)

theorem maxwell_dirac_joint_cutoff_partition_locally_uniform {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    TendstoLocallyUniformlyOn (maxwellDiracJointCutoffPartition hm hL)
      (maxwellTransversePartition hm hL) atTop univ :=
  entire_family_locally_uniform_of_disc_bound _ _ (maxwell_dirac_joint_cutoff_partition_entire hm hL)
    (maxwellDiracPartitionDiscBound hm hL) (maxwell_dirac_partition_disc_bound_nonneg hm hL)
    (maxwell_dirac_joint_cutoff_partition_disc_bound hm hL)
    (maxwell_dirac_joint_cutoff_expectation_tendsto hm hL)

/-- The literal sign-symmetric ordinary photon cutoff is tied to the
charged difference set; its partition converges locally uniformly too. -/
theorem maxwell_dirac_compatible_cutoff_partition_locally_uniform {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) :
    TendstoLocallyUniformlyOn (maxwellDiracCompatibleCutoffPartition hm hL)
      (maxwellTransversePartition hm hL) atTop univ :=
  entire_family_locally_uniform_of_disc_bound _ _
    (fun s => maxwell_dirac_joint_cutoff_partition_entire hm hL
      (s, maxwellRawModeCutoff (maxwellCompatiblePhotonModes s)))
    (maxwellDiracPartitionDiscBound hm hL) (maxwell_dirac_partition_disc_bound_nonneg hm hL)
    (fun s => maxwell_dirac_joint_cutoff_partition_disc_bound hm hL
      (s, maxwellRawModeCutoff (maxwellCompatiblePhotonModes s)))
    (maxwell_dirac_compatible_cutoff_expectation_tendsto hm hL)

theorem maxwell_dirac_cutoff_iterated_deriv_locally_uniform {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun s => iteratedDeriv n (maxwellDiracCutoffPartition hm hL s))
      (iteratedDeriv n (maxwellTransversePartition hm hL)) atTop univ :=
  entire_family_iterated_deriv_locally_uniform _ _ (maxwell_dirac_cutoff_partition_entire hm hL)
    (maxwell_dirac_cutoff_partition_locally_uniform hm hL) n

theorem maxwell_dirac_joint_cutoff_iterated_deriv_locally_uniform {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun su => iteratedDeriv n (maxwellDiracJointCutoffPartition hm hL su))
      (iteratedDeriv n (maxwellTransversePartition hm hL)) atTop univ :=
  entire_family_iterated_deriv_locally_uniform _ _ (maxwell_dirac_joint_cutoff_partition_entire hm hL)
    (maxwell_dirac_joint_cutoff_partition_locally_uniform hm hL) n

theorem maxwell_dirac_compatible_cutoff_iterated_deriv_locally_uniform {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun s => iteratedDeriv n (maxwellDiracCompatibleCutoffPartition hm hL s))
      (iteratedDeriv n (maxwellTransversePartition hm hL)) atTop univ :=
  entire_family_iterated_deriv_locally_uniform _ _
    (fun s => maxwell_dirac_joint_cutoff_partition_entire hm hL
      (s, maxwellRawModeCutoff (maxwellCompatiblePhotonModes s)))
    (maxwell_dirac_compatible_cutoff_partition_locally_uniform hm hL) n

/-- Electromagnetic Taylor coefficients are factorial-scaled actual
coupling derivatives of the finite compatible source and its limit. -/
theorem maxwell_dirac_compatible_taylor_coefficients_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (n : ℕ) :
    Tendsto (fun s => iteratedDeriv n (maxwellDiracCompatibleCutoffPartition hm hL s) 0 /
      (n.factorial : ℂ)) atTop
      (𝓝 (iteratedDeriv n (maxwellTransversePartition hm hL) 0 / (n.factorial : ℂ))) :=
  ((maxwell_dirac_compatible_cutoff_iterated_deriv_locally_uniform hm hL n).tendsto_at
    (mem_univ (0 : ℂ))).div_const _

/-- Carrier-only finite determinants have the same convergent Taylor
coefficients. The compatible ordinary photon cutoff can be inserted
using the exact function equality above. -/
theorem maxwell_dirac_cutoff_taylor_coefficients_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (n : ℕ) :
    Tendsto (fun s => iteratedDeriv n (maxwellDiracCutoffPartition hm hL s) 0 /
      (n.factorial : ℂ)) atTop
      (𝓝 (iteratedDeriv n (maxwellTransversePartition hm hL) 0 / (n.factorial : ℂ))) :=
  ((maxwell_dirac_cutoff_iterated_deriv_locally_uniform hm hL n).tendsto_at
    (mem_univ (0 : ℂ))).div_const _

/-- At every real charge, the actual finite expectations are eventually
nonzero. Thus their normalized coupling derivatives are eventually
ordinary well-defined ratios. -/
theorem maxwell_dirac_compatible_partition_eventually_ne_zero {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (e : ℝ) :
    ∀ᶠ s in atTop, maxwellDiracCompatibleCutoffPartition hm hL s (e : ℂ) ≠ 0 :=
  ((maxwell_dirac_compatible_cutoff_partition_locally_uniform hm hL).tendsto_at
    (mem_univ (e : ℂ))).eventually_ne (maxwell_transverse_partition_ne_zero hm hL e)

/-- At each real charge the limiting partition is nonzero, so coupling
derivatives normalized by that same partition also converge. This is a
ratio of actual finite expectations, not a graph-normalization premise. -/
theorem maxwell_dirac_compatible_normalized_derivatives_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (n : ℕ) (e : ℝ) :
    Tendsto (fun s => iteratedDeriv n (maxwellDiracCompatibleCutoffPartition hm hL s) (e : ℂ) /
      maxwellDiracCompatibleCutoffPartition hm hL s (e : ℂ)) atTop
      (𝓝 (iteratedDeriv n (maxwellTransversePartition hm hL) (e : ℂ) /
        maxwellTransversePartition hm hL (e : ℂ))) :=
  ((maxwell_dirac_compatible_cutoff_iterated_deriv_locally_uniform hm hL n).tendsto_at
    (mem_univ (e : ℂ))).div
      ((maxwell_dirac_compatible_cutoff_partition_locally_uniform hm hL).tendsto_at
        (mem_univ (e : ℂ))) (maxwell_transverse_partition_ne_zero hm hL e)

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Maxwell derivative audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.entire_family_locally_uniform_of_disc_bound,
    `UV.ExpandedFredholm.entire_family_iterated_deriv_locally_uniform,
    `UV.ExpandedFredholm.maxwell_dirac_compatible_partition_eq_cutoff,
    `UV.ExpandedFredholm.maxwell_dirac_cutoff_partition_locally_uniform,
    `UV.ExpandedFredholm.maxwell_dirac_joint_cutoff_partition_locally_uniform,
    `UV.ExpandedFredholm.maxwell_dirac_compatible_cutoff_partition_locally_uniform,
    `UV.ExpandedFredholm.maxwell_dirac_cutoff_iterated_deriv_locally_uniform,
    `UV.ExpandedFredholm.maxwell_dirac_joint_cutoff_iterated_deriv_locally_uniform,
    `UV.ExpandedFredholm.maxwell_dirac_compatible_cutoff_iterated_deriv_locally_uniform,
    `UV.ExpandedFredholm.maxwell_dirac_compatible_taylor_coefficients_tendsto,
    `UV.ExpandedFredholm.maxwell_dirac_cutoff_taylor_coefficients_tendsto,
    `UV.ExpandedFredholm.maxwell_dirac_compatible_partition_eventually_ne_zero,
    `UV.ExpandedFredholm.maxwell_dirac_compatible_normalized_derivatives_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing Maxwell derivative root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Maxwell derivative axiom {dependency}"
  Lean.logInfo m!"Maxwell derivative roots passed: {roots.size}"
  Lean.logInfo m!"Maxwell derivative namespace audit passed: {names.length}"
  Lean.logInfo m!"Maxwell derivative transitive axioms: {state.axioms.toList}"
