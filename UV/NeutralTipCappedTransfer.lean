import UV.NeutralTipCoulombForm
import UV.NeutralTipSlabReadout
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! Cutoff removal on the operator side of the unperturbed one-pair
transfer. All estimates are in the energy coordinates of the free form. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory Real Set Filter UV.NeutralTipMaxwell UV.SectorPlane
open scoped Topology ComplexInnerProductSpace
open private heat_diff form_sa from UV.NeutralTipSlabVariation
private abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem positive_norm_bound (A : Op H) (sa : IsSelfAdjoint A) {q : ℝ} (hq : 0≤q)
    (bound : ∀ x, 0≤A.reApplyInnerSelf x ∧ A.reApplyInnerSelf x≤q*‖x‖^2) : ‖A‖≤q := by
  have nn : 0≤A := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr ⟨sa,fun x => (bound x).1⟩
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ hq nn).mpr
  apply (ContinuousLinearMap.le_def ..).mpr
  refine ⟨(IsSelfAdjoint.algebraMap (Op H) (.all q)).sub sa,?_⟩
  intro x
  change 0≤(⟪(algebraMap ℝ (Op H) q - A) x,x⟫).re
  rw [ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re,sub_nonneg,
    Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]
  change (⟪A x,x⟫).re ≤ (⟪(q:ℂ) • x,x⟫).re
  rw [inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K]
  change (⟪A x,x⟫).re ≤ ((q:ℂ)*((‖x‖:ℂ)^2)).re
  rw [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  exact (bound x).2

/-- For energy-coordinate representations of the two Coulomb forms, their
operator norm difference is controlled by the true radial core integral.
The dense test core can carry Hilbert-valued radial wavefunctions. -/
theorem coulomb_form_cutoff_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ : Fin 3→ℝ} {d V N : ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i) (hv : 0<V) (hN : 0<N)
    (z : ℝ→Spatial) (mz : Measurable z) (A : Op H) (sa : IsSelfAdjoint A)
    {core : Set H} (dense : Dense core)
    (tests : ∀ x∈core, ∃ ψ ψ' : ℝ→E, (∀ r,HasDerivAt ψ (ψ' r) r) ∧
      Continuous ψ' ∧ ψ 1=0 ∧ (∫ r in (0:ℝ)..1,r^4*‖ψ' r‖^2) ≤ ‖x‖^2 ∧
      A.reApplyInnerSelf x =
        ∫ r in Ioc 0 1,r^4*‖ψ r‖^2*(coulombEnergy δ V r (z r)-min (coulombEnergy δ V r (z r)) N)) :
    ‖A‖ ≤ ((26/(V*d^3))^2/N)*(4/9:ℝ) := by
  let q := ((26/(V*d^3))^2/N)*(4/9:ℝ)
  have hq : 0≤q := by dsimp [q]; positivity
  apply positive_norm_bound A sa hq
  intro x
  apply dense.induction (P:=fun y => 0≤A.reApplyInnerSelf y ∧ A.reApplyInnerSelf y≤q*‖y‖^2) _ _ x
  · intro x hx
    obtain ⟨ψ,ψ',diff,cont,wall,kin,eqn⟩ := tests x hx
    obtain ⟨_,pos,cap⟩ := neutral_coulomb_cap_form hd hδ hv hN z mz diff cont wall
    rw [eqn]
    exact ⟨pos,cap.trans (mul_le_mul_of_nonneg_left kin hq)⟩
  · exact (isClosed_le continuous_const A.reApplyInnerSelf_continuous).inter
      (isClosed_le A.reApplyInnerSelf_continuous (by fun_prop))

private theorem positive_one_add_unit (A : Op H) (nn : 0≤A) : IsUnit (1+A) := by
  have hn : (-1:ℝ)∉spectrum ℝ A := fun h => (by norm_num : ¬ 0≤(-1:ℝ)) (spectrum_nonneg_of_nonneg nn h)
  have hu := spectrum.notMem_iff.mp hn
  simpa only [map_neg,map_one,←neg_add',IsUnit.neg_iff] using hu

/-- Norm convergence of the capped heat operator for a nonnegative
Coulomb form with a 1/N bound in the free energy norm. This also covers
continuous spectrum and either sign of the electric charge. -/
theorem coulomb_cutoff_heat_limit [Nontrivial H] (U D : Op H) (Dn : ℕ→Op H) (sa : IsSelfAdjoint U)
    (nn : 0≤D) (sn : ∀ n,IsSelfAdjoint (Dn n)) {M : ℝ}
    (bound : ∀ n : ℕ, 0<n → ‖D-Dn n‖≤M/n) (e t : ℝ) :
    Tendsto (fun n => cfc (inverseHeat t) (formResolvent U (Dn n) (e^2))) atTop
      (𝓝 (cfc (inverseHeat t) (formResolvent U D (e^2)))) := by
  have dif : Tendsto Dn atTop (𝓝 D) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (tendsto_const_div_atTop_nhds_zero_nat M)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simpa only [norm_sub_rev (Dn n) D] using bound n hn
  have unit := positive_one_add_unit _ (smul_nonneg (sq_nonneg e) nn)
  have inv := (differentiableAt_inverse (𝕜:=ℝ) unit).continuousAt.tendsto.comp
    ((dif.const_smul (e^2)).const_add (1:Op H))
  let R := formResolvent U D (e^2)
  let Rn := fun n => formResolvent U (Dn n) (e^2)
  have conv : Tendsto Rn atTop (𝓝 R) := (inv.const_mul U).mul_const U
  let S := Metric.closedBall (0:ℝ) (‖R‖+1)
  have cover : ∀ᶠ n in atTop, spectrum ℝ (Rn n)⊆S :=
    (conv.norm.eventually_lt_const (by linarith : ‖R‖<‖R‖+1)).mono fun n hn =>
      (spectrum.subset_closedBall_norm ..).trans (Metric.closedBall_subset_closedBall hn.le)
  have sr : spectrum ℝ R⊆S := (spectrum.subset_closedBall_norm ..).trans
    (Metric.closedBall_subset_closedBall (by linarith))
  exact conv.cfc (isCompact_closedBall ..) _ cover (Eventually.of_forall fun n => form_sa sa (sn n) _) sr
    (form_sa sa ((ContinuousLinearMap.nonneg_iff_isPositive _).mp nn).isSelfAdjoint _) (heat_diff _).continuous.continuousOn

/-- Equality of every bounded Coulomb transfer with its path integral
passes to equality for the uncapped pair Hamiltonian. The vectors and
the radial path preparation stay fixed throughout the cutoff limit. -/
theorem uncapped_pair_matrix_of_bounded_feynman_kac [Nontrivial H] {T d s : ℝ}
    (hd : 0<d) (hs : s∈Icc 0 T)
    (μ : Measure (NeutralHopSample T)) [IsFiniteMeasure μ]
    (U D : Op H) (Dn : ℕ→Op H) (sa : IsSelfAdjoint U) (nn : 0≤D)
    (sn : ∀ n, IsSelfAdjoint (Dn n)) {M : ℝ} (bound : ∀ n : ℕ, 0<n → ‖D-Dn n‖≤M/n)
    (pair w : H) (e c : ℝ)
    (boundedFK : ∀ n : ℕ,
      ⟪pair,cfc (inverseHeat (T-s)) (formResolvent U (Dn n) (e^2)) w⟫ =
        ((c*(∫ x,exp (-(e^2*cappedHopCost d s n x)) ∂μ):ℝ):ℂ)) :
    ⟪pair,cfc (inverseHeat (T-s)) (formResolvent U D (e^2)) w⟫ =
      ((c*(∫ x,exp (-(e^2*timedPhysicalCost d (s,x))) ∂μ):ℝ):ℂ) := by
  let L := (innerSL ℂ pair).comp (ContinuousLinearMap.apply ℂ H w)
  have left := L.continuous.continuousAt.tendsto.comp (coulomb_cutoff_heat_limit U D Dn sa nn sn bound e (T-s))
  have right := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((neutral_capped_readout_limit hd hs μ e).const_mul c)
  exact tendsto_nhds_unique (left.congr boundedFK) right

end UV.SeamResummed
