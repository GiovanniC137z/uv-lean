import UV.SwitchedReturnCovariance
import UV.SwitchedFinishQuota
import UV.SwitchedFinishSpace
import UV.SwitchedCoulombSewing
/-! Uniform bound for the complete two-hop electric cost, with
reverse-current cancellation only in the short contractible case. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

variable {T d : ℝ}

theorem switch_gauss (hd:0<d) (q:ReturnHistory T) (slab:q.1.1∈returnTimes T)
    (wall:∀ v∈Icc 0 T,q.1.2.val v≤1) :
    returnGauss d q ≤ 26/((2*π/d)^3*d^3)*switchAction q.1.1.1 q.1.1.2 q.1.2 := by
  let c := 26/((2*π/d)^3*d^3)
  let p := q.1.2
  have nn : 0≤c := by unfold c;positivity
  have i := action_integrable slab.1.le slab.2.2.le p
  unfold switchAction returnGauss
  rw [←integral_const_mul]
  have ii := i.mono_set Ioc_subset_Icc_self
  refine integral_mono_of_nonneg ?_ (ii.const_mul c) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have ok : v∈Icc 0 T := ⟨(slab.1.trans hv.1).le,hv.2.trans slab.2.2.le⟩
    exact (coulomb_energy_bound (V:=(2*π/d)^3) hd (fun _=>le_rfl) (by positivity)
      (p.property _ ok) (firstLift q)).2.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have ok : v∈Icc 0 T := ⟨(slab.1.trans hv.1).le,hv.2.trans slab.2.2.le⟩
    have hp := p.property _ ok
    have h := (coulomb_energy_bound (δ:=fun _=>d) hd (fun _=>le_rfl)
      (V:=(2*π/d)^3) (by positivity) hp (firstLift q)).2.2
    exact h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀
      ((one_le_inv₀ hp).mpr (wall v ok)) (by decide : (8:ℕ)≠0)) nn)

private theorem short_control {r u b τ R : ℝ} (hb:0<b) (cap:b≤1)
    (dt:0<τ) (sh:τ≤b^5) (one:1≤R) (inc:(u-r)^2/τ≤R) :
    (r-u)^2/b^4 + τ/b^3 ≤ 2*R := by
  rw [sub_sq_comm]
  have t₄ := sh.trans (pow_le_pow_of_le_one hb.le cap (by decide : (4:ℕ)≤5))
  have t₃ := sh.trans (pow_le_pow_of_le_one hb.le cap (by decide : (3:ℕ)≤5))
  linarith only [inc,one,div_le_div_of_nonneg_left (sq_nonneg (u-r)) dt t₄,
    (div_le_one (by positivity : 0<b^3)).mpr t₃]

set_option maxHeartbeats 1100000 in
theorem switch_cost_bound (hd:0<d) :
    ∃ D>0, ∀ q:ReturnHistory T, q.1.1∈returnTimes T → (∀ v∈Icc 0 T,q.1.2.val v≤1) →
    ∀ R:ℝ,Controlled q.1.1.1 q.1.1.2 q.1.2 R →
      (1≤chartEnergy d q ∧ ‖firstLift q‖+‖lastLift d q‖≤2*chartEnergy d q ∧
      returnCost d q ≤ D*(chartEnergy d q)^3*R^2) := by
  obtain ⟨C,hc,full⟩ := full_pair_variance_bound hd
  obtain ⟨K,hk,reverse⟩ := switched_return_variance hd
  let L := 2*π/d
  let U := 1+4/L^2
  let B := 26/((2*π/d)^3*d^3)
  have hL : 0<L := by unfold L;positivity
  have pu : 1≤U := le_add_of_nonneg_right (by positivity)
  have u0 := zero_lt_one.trans_le pu
  have pb : 0≤B := by unfold B;positivity
  refine ⟨2*C*U^2+2*K+B,by positivity,?_⟩
  intro q slab wall R good
  obtain ⟨hs,ht⟩ := switch_times slab
  have hr : firstR q∈Ioc (0:ℝ) 1 := ⟨q.1.2.property _ hs,wall _ hs⟩
  have hu : lastR q∈Ioc (0:ℝ) 1 := ⟨q.1.2.property _ ht,wall _ ht⟩
  let b := min (firstR q) (lastR q)
  let F := chartEnergy d q
  let τ := q.1.1.2-q.1.1.1
  have hb : 0<b := lt_min hr.1 hu.1
  have cap : b≤1 := (min_le_left _ _).trans hr.2
  have dt : 0<τ := sub_pos.mpr slab.2.1
  obtain ⟨one,len,_,lin,z⟩ := lift_energy_bounds hr hu q.2.2.2 (lastLift d q)
  change 1≤F at one
  change (‖firstLift q‖+‖lastLift d q‖)^2 ≤ 2*F at len
  change ‖firstLift q‖^2 ≤ F at z
  obtain ⟨rr,act,inc,alt⟩ := good
  have f0 : 0<F := zero_lt_one.trans_le one
  have r0 : 0<R := zero_lt_one.trans_le rr
  have f3 : F≤F^3 := le_self_pow₀ one (by decide)
  have r2 : R≤R^2 := le_self_pow₀ rr (by decide)
  refine ⟨one,lin,?_⟩
  have ga : returnGauss d q ≤ B*F^3*R^2 := by
    apply (switch_gauss hd q slab wall).trans
    change B*_≤_
    exact mul_le_mul (le_mul_of_one_le_right pb (one_le_pow₀ one)) (act.trans r2)
      (action_nn ..) (by positivity)
  have general (h:b⁻¹ ≤ U*F*R) : returnPhoton d q ≤ 2*C*U^2*F^3*R^2 := by
    have g := (full hb (min_le_left ..) (min_le_right ..) hr.2 hu.2 0 τ q.2.2.1
      (firstLift q) (lastLift d q)).2
    exact (g.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (inv_nonneg.mpr hb.le) h 2) hc.le) len (sq_nonneg _) (by positivity))).trans_eq (by ring)
  have photon : returnPhoton d q ≤ 2*C*U^2*F^3*R^2+2*K*F^3*R^2 := by
    rcases alt with bad|⟨short,rm,um⟩
    · apply le_add_of_le_of_nonneg (general _) (by positivity)
      exact bad.trans (le_mul_of_one_le_left r0.le (one_le_mul_of_one_le_of_one_le pu one))
    by_cases winding : q.2.1=0
    · have hl : lastLift d q = -(firstLift q) := by
        rw [lastLift,winding,show orderedHopLattice (2*π/d) 0=0 by ext; simp [orderedHopLattice],zero_sub]
      have eq : returnPhoton d q = returnHalfVariance d (firstR q) (lastR q) τ (firstLift q) := by
        simp only [returnPhoton,hl,reversed_pair_spectrum]
        exact (frequency_sum_half_variance hd hr.1 hu.1 dt.le _).2
      apply le_add_of_nonneg_of_le (by positivity)
      rw [eq]
      apply (reverse hb cap (min_le_left ..) (min_le_right ..) dt.le _).trans
      rw [radialRatio,abs_of_pos dt] at inc
      have diff := short_control (r:=firstR q) (u:=lastR q) hb cap dt short rr inc
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (z.trans f3) hk.le)
        (diff.trans (mul_le_mul_of_nonneg_left r2 zero_le_two)) (by positivity) (by positivity)).trans_eq
        (by ring)
    · apply le_add_of_le_of_nonneg (general _) (by positivity)
      have period : L≤‖firstLift q+lastLift d q‖ := by
        rw [lastLift,add_sub_cancel]
        exact orderedHop_lattice_gap hL.le winding
      have h := wind_energy hb hr.1 hu.1 hL rm um q.2.2.2 (lastLift d q) period
      exact h.trans ((mul_le_mul_of_nonneg_right (show 4/L^2≤U from le_add_of_nonneg_left zero_le_one)
        f0.le).trans (le_mul_of_one_le_right (by positivity) rr))
  unfold returnCost
  change _≤_*F^3*R^2
  linarith only [photon,ga]

end UV.ClosedReturn
