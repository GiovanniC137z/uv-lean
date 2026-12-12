import UV.ContinueSeamSelectionPath
import UV.NeutralFinishWindow
import UV.ExpandedNeutralRadialOperator
import UV.MovingAngularNovGround

/-! The charged ground half-density lies in the neutral generator domain.
The neutral Green operator applied to (E−j²/r⁸)u is exactly u. -/
noncomputable section
namespace UV.SeamAngular

open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.OpticalPairVolume
open UV.OpticalCurrentCone UV.NeutralTipCharge UV.ExpandedNeutralRadial UV.ExpandedNormalWord
open MeasureTheory Real Set Filter
open scoped Topology
open private UV.OpticalPairVolume.outerSol from UV.NeutralTipGreen

private theorem collar_decay {j E : ℝ} {u g : ℝ→ℝ} (hj : 0<j)
    (H : NormalizedDirichletMode j E u g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), |u r| ≤ A*r^11 := by
  let c := j/6
  have hc : 0<c := by unfold c; positivity
  have hD : 0 < j^2-(3*c)^2 := by unfold c; nlinarith [sq_pos_of_pos hj]
  have he : 0<E := (by positivity : 0<2+j^2).trans H.energy_floor
  have hlim : Tendsto (fun r : ℝ => E*r^8) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=E) (f:=𝓝[>] (0:ℝ))).mul (((continuous_id.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto).pow 8)
  obtain ⟨h,⟨hh0,hh1⟩,hsm⟩ := (((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r from self_mem_nhdsWithin).and
    (eventually_lt_nhds zero_lt_one |>.filter_mono nhdsWithin_le_nhds)).and (hlim.eventually_lt_const hD)).exists
  have hh : 0<h := hh0
  let B := |u h|/barrier c h
  have hb : 0 ≤ B := div_nonneg (abs_nonneg _) (barrier_pos hh).le
  refine ⟨B*(6/c^3),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hh).filter_mono nhdsWithin_le_nhds] with r hr hrh
  have hp : 0<r := hr
  apply (dirichlet_mode_bound hc hh he.le (H.cont.mono (Icc_subset_Icc_right hh1.le)) H.zero
    (fun x hx => H.first x ⟨hx.1,hx.2.trans hh1⟩) (fun x hx => H.second x ⟨hx.1,hx.2.trans hh1⟩)
    hsm.le r ⟨hp.le,hrh.le⟩).trans
  have hx := Real.pow_div_factorial_le_exp (c/r^3) (show 0 ≤ c/r^3 by positivity) 3
  norm_num [Nat.factorial] at hx
  change B * (r^2 * exp (-c/r^3)) ≤ _
  rw [neg_div,Real.exp_neg]
  have hi := one_div_le_one_div_of_le (by positivity : (0:ℝ)<(c/r^3)^3/6) hx
  rw [one_div] at hi
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (sq_nonneg r)) hb).trans
  field_simp
  exact le_rfl

private theorem force_continuous {j E : ℝ} {u g : ℝ→ℝ} (hj : 0<j)
    (H : NormalizedDirichletMode j E u g) :
    ContinuousOn (fun r => (E-j^2/r^8)*u r) (Icc 0 1) := by
  suffices h : ContinuousOn (fun r => j^2/r^8*u r) (Icc 0 1) by
    simpa only [sub_mul] using ((continuousOn_const (c:=E)).mul H.cont).sub h
  intro r hr
  rcases hr.1.eq_or_lt with he|hp
  · subst r
    apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
    rw [←continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,show j^2/(0:ℝ)^8*u 0=0 by simp]
    obtain ⟨A,_,h⟩ := collar_decay hj H
    apply squeeze_zero_norm' _ (show Tendsto (fun x : ℝ => j^2*A*x^3) (𝓝[>] 0) (𝓝 0) by
      simpa using (tendsto_const_nhds (x:=j^2*A) (f:=𝓝[>] (0:ℝ))).mul (((continuous_id.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto).pow 3))
    filter_upwards [self_mem_nhdsWithin,h] with x hx hu
    have hp : 0<x := hx
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0≤j^2/x^8),Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0≤j^2/x^8)).trans (by field_simp; exact le_rfl)
  · exact (continuousWithinAt_const.div (continuousWithinAt_id.pow 8) (by positivity)).mul (H.cont r hr)

private theorem extend {f : ℝ→ℝ} (hc : ContinuousOn f (Icc 0 1)) :
    ∃ F : ℝ→ℝ, Continuous F ∧ EqOn F f (Icc 0 1) := by
  refine ⟨fun x => f (max 0 (min x 1)), hc.comp_continuous (by fun_prop)
    (fun x => ⟨le_max_left ..,max_le zero_le_one (min_le_right ..)⟩),?_⟩
  intro x hx
  simp [min_eq_left hx.2,max_eq_right hx.1]

theorem selection_green_eq :
    neutralRadialGreenOperator = neutralGreenOperator := by
  ext f : 1
  apply Lp.ext
  have hin : ∀ᵐ r ∂radialMeasure,r∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [radial_green_operator_apply f,neutralGreenOperator_coe f,hin] with r h h' hr
  refine h.trans (Eq.trans ?_ h'.symm)
  apply integral_congr_ae
  filter_upwards [hin] with s hs
  rw [neutralKernel,if_pos ⟨hr,hs⟩,UV.RoughCurvature.neutralCollarGreen,neutralGreen,UV.OpticalPairVolume.outerSol]
  ring

theorem selection_charge_green {j E : ℝ} {u g : ℝ→ℝ} (hj : 0<j)
    (H : NormalizedDirichletMode j E u g) :
    ∃ f : RealRadialL2, let z := radialComplexLift f; (∀ᵐ r ∂radialMeasure,z r=(((E-j^2/r^8)*u r:ℝ):ℂ)) ∧
      (∀ᵐ r ∂radialMeasure,complexNeutralGreen z r=(u r:ℂ)) := by
  obtain ⟨q,hq,eq⟩ := extend (force_continuous hj H)
  let f := regularRadial q hq
  let w := neutralResponse f
  let G := neutralGreenGradient q
  have hW (x : ℝ) (hx : x ∈ Ioo 0 1) : w x = neutralGreenApplied q x :=
    neutralResponse_at_continuous f q hq (regularRadial_coe q hq) hx
  have hfirst (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt w (G x) x := by
    apply (neutralGreen_solves q hq hx).1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hW y hy
  have hsol := UV.ExpandedRadialOperator.positivePotential_dirichlet_unique (fun x => 2 / x ^ 2)
    (fun x => w x - u x) (fun x => G x - g x)
    (fun x hx => by have hx0 := hx.1; positivity)
    ((neutralResponse_continuous f).continuousOn.sub H.cont)
    (by change neutralResponse f 0 - u 0 = 0; rw [(neutralResponse_dirichlet f).1,H.zero,sub_self])
    (by change neutralResponse f 1 - u 1 = 0; rw [(neutralResponse_dirichlet f).2,H.one,sub_self])
    (fun x hx => (hfirst x hx).sub (H.first x hx))
    (fun x hx => by
      convert (neutralGreen_solves q hq hx).2.sub (H.second x hx) using 1
      rw [← hW x hx,eq (Ioo_subset_Icc_self hx)]
      unfold potential
      ring)
  have hin : ∀ᵐ r ∂radialMeasure,r∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  refine ⟨f,?_,?_⟩
  · filter_upwards [Complex.ofRealCLM.coeFn_compLpL f,regularRadial_coe q hq,hin] with r h h' hr
    exact h.trans (congrArg Complex.ofReal (h'.trans (eq (Ioc_subset_Icc_self hr))))
  rw [complex_neutral_green_lift,selection_green_eq]
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (neutralGreenOperator f),neutralGreenOperator_coe f,hin] with r h h' hr
  exact h.trans (congrArg Complex.ofReal (h'.trans (sub_eq_zero.mp (hsol r (Ioc_subset_Icc_self hr)))))

end UV.SeamAngular
