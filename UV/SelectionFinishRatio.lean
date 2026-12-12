import UV.SelectionFinishMode

/-! Bounded change of terminal preparation from the neutral to the
charged positive radial ground state. -/
noncomputable section
namespace UV.SeamAngular
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.OpticalPairVolume
open UV.OpticalCurrentCone UV.NeutralTipCharge UV.ExpandedNeutralRadial
open MeasureTheory Real Set Filter
open scoped Topology
open private collar_decay extend from UV.SelectionFinishMode
open private UV.OpticalPairVolume.smooth_neutral_mode from UV.OpticalVolumeHeatLaw

private abbrev base (r : ℝ) := r^2*neutralProfile r

private theorem base_cont : Continuous base := by
  let N := sqrt (∫ y,y^4*regularProfile y^2 ∂interior)
  have eq : base=fun r => neutralEigenfunction neutralFrequency r / N := by
    ext r
    by_cases hr : r = 0
    · simp [hr,base,neutral_first_regular_mode.2.1]
    unfold base neutralProfile regularProfile N
    rw [←mul_div_assoc,←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ hr)]
    rfl
  rw [eq]
  exact (continuous_neutral_eigenfunction _).div_const _

private theorem base_pos (r) (hr : r ∈ Ioo (0:ℝ) 1) : 0<base r :=
  mul_pos (sq_pos_of_pos hr.1) (neutral_profile_normalized.2.1 _ hr)

private theorem base_lower : ∃ L : ℝ, 0<L ∧ ∀ r ∈ Icc (1/2 : ℝ) 1, L*(1-r) ≤ base r := by
  let N := sqrt (∫ y,y^4*regularProfile y^2 ∂interior)
  let f := neutralEigenfunction neutralFrequency
  have eq : base=fun r => f r / N := by
    ext r
    by_cases hr : r=0
    · simp [hr,base,f,neutral_first_regular_mode.2.1]
    unfold base neutralProfile regularProfile f N
    rw [←mul_div_assoc,←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ hr)]
    rfl
  have h := UV.OpticalPairVolume.smooth_neutral_mode neutralFrequency
  have h' := (contDiff_infty_iff_deriv.mp h).2
  have hn : NormalizedDirichletMode 0 (neutralFrequency^2) base (fun r => deriv f r / N) := by
    refine ⟨base_cont.continuousOn,by simp [base],by simp [eq,f,neutral_first_regular_mode.2.2.1],?_,?_,?_⟩
    · intro r _
      rw [eq]
      exact ((h.differentiable (by simp)).differentiableAt.hasDerivAt).div_const _
    · intro r hr
      rw [eq]
      convert (((h'.differentiable (by simp)).differentiableAt (x:=r)).hasDerivAt.div_const N) using 1
      have ev := neutral_first_regular_mode.2.2.2.2 r hr
      unfold potential f
      simp only [zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
      rw [show deriv (deriv (neutralEigenfunction neutralFrequency)) r =
        2/r^2*neutralEigenfunction neutralFrequency r-neutralFrequency^2*neutralEigenfunction neutralFrequency r by linarith]
      ring
    · rw [←restrict_Ioo_eq_restrict_Ioc]
      refine Eq.trans (integral_congr_ae ?_) neutral_profile_normalized.2.2.2.2
      exact Eventually.of_forall fun r => by unfold base; ring
  exact UV.MovingChargedDepth.ground_outer_lower hn base_pos

/-- Positive charged endpoint preparation in neutral ground coordinates.
The bound holds at both singular and regular ends. -/
theorem selection_terminal_ratio {j E : ℝ} {u g : ℝ→ℝ} (hj : 0<j)
    (H : NormalizedDirichletMode j E u g) (hp : ∀ r ∈ Ioo 0 1,0<u r) :
    ∃ f : ℝ→ℝ, Measurable f ∧ (∃ C,∀ r,f r∈Icc (0:ℝ) C) ∧
      (∀ r ∈ Ioo 0 1,(r^2*neutralProfile r)*f r=u r) := by
  obtain ⟨v,cv,hv⟩ := extend H.cont
  let f := fun r => v r / base r
  have mf : Measurable f := cv.measurable.div base_cont.measurable
  have eq (r) (hr : r∈Ioo (0:ℝ) 1) : f r=u r/base r := by
    unfold f
    rw [hv (Ioo_subset_Icc_self hr)]
  have pos (r) (hr : r∈Ioo (0:ℝ) 1) : 0<f r := (eq r hr).symm ▸ div_pos (hp _ hr) (base_pos _ hr)
  refine ⟨(Ioo 0 1).indicator f,mf.indicator measurableSet_Ioo,?_,fun r hr => ?_⟩
  case refine_2 =>
    rw [indicator_of_mem hr,eq r hr,←mul_div_assoc]
    exact mul_div_cancel_left₀ _ (base_pos r hr).ne'
  obtain ⟨A,ha,hA⟩ := collar_decay hj H
  have hv0 := actual_neutral_tip.1
  have hlim := actual_neutral_tip.2.eventually_const_lt (half_lt_self hv0)
  have hnear : ∀ᶠ r in 𝓝[>] (0:ℝ), f r ≤ A/(neutralTipValue/2) := by
    filter_upwards [self_mem_nhdsWithin,hA,hlim,(eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hu hl hh
    have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨hr,hh⟩
    rw [eq r hr',(div_le_div_iff₀ (base_pos _ hr') (half_pos hv0))]
    have h2 : u r ≤ A*r^2 := (le_abs_self _).trans (hu.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr'.1.le hr'.2.le (by decide)) ha))
    refine (mul_le_mul_of_nonneg_right h2 (half_pos hv0).le).trans ?_
    unfold base
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl.le (sq_nonneg _)) ha
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  let a := min ε (1/2)
  have pa : 0<a := lt_min hε (by norm_num)
  have ca : ContinuousOn f (Icc a (1/2)) := cv.continuousOn.div base_cont.continuousOn
    (fun r hr => (base_pos _ ⟨pa.trans_le hr.1,hr.2.trans_lt (by norm_num)⟩).ne')
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (min_le_right ..)) ca
  obtain ⟨L,hl,hL⟩ := base_lower
  obtain ⟨C,hc,hC⟩ := classical_boundary_tent H.cont H.zero H.one H.first H.second
  let D := max (A/(neutralTipValue/2)) (max (f x) (C/L))
  have hd : 0 ≤ D := le_trans (by positivity) (le_max_left ..)
  refine ⟨D,fun r => ?_⟩
  by_cases hr : r ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hr]
    refine ⟨(pos _ hr).le,?_⟩
    rcases lt_or_ge r a with h|h
    · exact (show f r ≤ _ from he ⟨hr.1,h.trans_le (min_le_left ..)⟩).trans (le_max_left ..)
    rcases le_total r (1/2) with h'|h'
    · exact (hmax (show r ∈ Icc a (1/2) from ⟨h,h'⟩)).trans ((le_max_left ..).trans (le_max_right ..))
    apply le_trans _ ((le_max_right ..).trans (le_max_right ..))
    rw [eq r hr,div_le_div_iff₀ (base_pos _ hr) hl]
    have h2 : u r ≤ C*(1-r) := (le_abs_self _).trans ((hC _ (Ioo_subset_Icc_self hr)).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sub_nonneg.mpr hr.2.le) hr.2.le) hc.le))
    refine (mul_le_mul_of_nonneg_right h2 hl.le).trans ?_
    rw [mul_assoc,mul_comm (1-r)]
    exact mul_le_mul_of_nonneg_left (hL r ⟨h',hr.2.le⟩) hc.le
  · rw [indicator_of_notMem hr]
    exact ⟨le_rfl,hd⟩

end UV.SeamAngular
