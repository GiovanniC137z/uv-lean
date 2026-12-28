import UV.ExchangeDepthShiftHeat

/-! A uniform quadratic tilt cost for the physical neutral heat, with no regularity assumption on the process. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation

theorem shifted_bound {a t : ℝ} (b : ℝ) (ha : 2*b^2<a) (ht : 0<t) (f : RadialL2) :
    ‖tilt b (radialRealPart (cfc (inverseHeat t) (complexNeutralGreen+a⁻¹ • (1:SpectralOp)) f))‖ ≤
      exp (2*b^2*t)*‖tilt b (radialRealPart f)‖ := by
  have h : b^2<a := by linarith [sq_nonneg b]
  have pa := (sq_nonneg b).trans_lt h
  have ha' := sub_pos.mpr h
  let c := a^2*t * (a-b^2)⁻¹
  have pos : 0≤c := by dsimp [c]; positivity
  have bd : -(a*t)+c ≤ 2*b^2*t := by
    dsimp [c]
    rw [←div_eq_mul_inv,←le_sub_iff_add_le',div_le_iff₀ ha']
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg b) ht.le) (sub_nonneg.mpr ha.le)]
  rw [shift_formula pa ht,ContinuousLinearMap.smul_apply,map_smul,map_smul,norm_smul,
    Real.norm_of_nonneg (exp_pos _).le]
  calc
    _ ≤ exp (-(a*t)) * (exp c*‖tilt b (radialRealPart f)‖) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply tilt_exponential _ _ _ _ pos f
      intro g
      rw [ContinuousLinearMap.smul_apply,map_smul,map_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
      dsimp [c]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (tilt_shift h g) (by positivity)
    _ ≤ _ := by
      rw [←mul_assoc,←Real.exp_add]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr bd) (norm_nonneg _)

theorem davies_heat {t : ℝ} (ht : 0<t) (b : ℝ) (f : RadialL2) :
    ‖tilt b (radialRealPart (neutralFriedrichsHeat t f))‖ ≤ exp (2*b^2*t)*‖tilt b (radialRealPart f)‖ := by
  haveI : Nontrivial RadialL2 := ⟨⟨neutralPreparedMode,0,fun h => by
    have h1 := neutral_prepared_mode_unit
    rw [h,norm_zero] at h1
    norm_num at h1⟩⟩
  let a := fun n : ℕ => (n:ℝ)+1
  let G := complexNeutralGreen
  let R := fun n => G+(a n)⁻¹ • (1:SpectralOp)
  have trend : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 0) := by
    exact ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      (fun n => by simp [a])
  have conv : Tendsto R atTop (𝓝 G) := by
    simpa only [zero_smul,add_zero] using ((trend.smul_const (1:SpectralOp)).const_add G)
  let S := Metric.closedBall (0:ℝ) (‖G‖+1)
  have nbd : ∀ᶠ n in atTop,‖R n‖<‖G‖+1 :=
    conv.norm.eventually_lt_const (lt_add_one ‖G‖)
  have cap : ∀ᶠ n in atTop,spectrum ℝ (R n)⊆S :=
    nbd.mono fun n hn =>
      (spectrum.subset_closedBall_norm (𝕜:=ℝ) (R n)).trans (Metric.closedBall_subset_closedBall hn.le)
  have ss : spectrum ℝ G⊆S :=
    (spectrum.subset_closedBall_norm (𝕜:=ℝ) G).trans (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one))
  have sa : IsSelfAdjoint G := complex_neutral_green_isPositive.isSelfAdjoint
  have self (n : ℕ) : IsSelfAdjoint (R n) := by
    change star (G+(a n)⁻¹ • (1:SpectralOp)) = G+(a n)⁻¹ • (1:SpectralOp)
    simp only [star_add,star_smul,star_trivial,star_one,sa.star_eq]
  have cfcLim : Tendsto (fun n => cfc (inverseHeat t) (R n)) atTop (𝓝 (cfc (inverseHeat t) G)) :=
    conv.cfc (isCompact_closedBall (0:ℝ) (‖G‖+1)) (inverseHeat t) cap (.of_forall self) ss sa
      (UV.SeamResummed.heat_diff t).continuous.continuousOn
  have applyLim : Tendsto (fun n => cfc (inverseHeat t) (R n) f) atTop (𝓝 (neutralFriedrichsHeat t f)) :=
    (ContinuousLinearMap.apply ℂ RadialL2 f).continuous.continuousAt.tendsto.comp cfcLim
  have top : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.atTop_add_const_right 1
  apply le_of_tendsto (((tilt b).continuous.continuousAt.tendsto.comp
    (radialRealPart.continuous.continuousAt.tendsto.comp applyLim)).norm)
  exact (top.eventually (eventually_gt_atTop (2*b^2))).mono fun n hn => shifted_bound b hn ht f

end UV.BandExchange
