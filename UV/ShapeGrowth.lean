import UV.ShapePressure

/-! Strict decrease in depth and a direct continuum lower bound. Dilating the mode integral alone gives divergence as depth approaches zero. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.FixedShape
local notation "V" => OSFourSpace
variable {a m δ σ : ℝ}



variable {r t α : ℝ}

theorem strict_mode (hm : 0<m) (hs : 0<σ) (ht : σ<t) {k : V} (hk : k ≠ 0) :
    modeLog m t k < modeLog m σ k := by
  have hk' := norm_pos_iff.mpr hk
  apply log_lt_log (by positivity)
  apply add_lt_add_left
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply exp_lt_exp.mpr
  exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)

theorem conversion (b : NormalReciprocalBasis) (hm : 0<m) (α : ℝ) (hr : 0<r) :
    powerLog b m α r = freeLog b m (sqrt (r^α)) := by
  rw [powerLog,radialVacuumLog_eq b hm zero_lt_one (rpow_pos_of_pos hr _),one_mul]

theorem strictly_decreasing (b : NormalReciprocalBasis) (hm : 0<m) (ha : 0<α)
    (hr : 0<r) (ht : r<t) :
    powerLog b m α t < powerLog b m α r ∧ bulk m α t < bulk m α r := by
  let k : NormalReciprocalLattice b := ⟨b 0,Submodule.subset_span ⟨0,rfl⟩⟩
  have hk : (k:V) ≠ 0 := b.ne_zero 0
  have hs := sqrt_pos.mpr (rpow_pos_of_pos hr α)
  have hst := sqrt_lt_sqrt (rpow_nonneg hr.le α) (rpow_lt_rpow hr.le ht ha)
  have h := modeLog_antitone m hs.le hst.le
  have hk' := strict_mode hm hs hst hk
  rw [conversion b hm _ hr, conversion b hm _ (hr.trans ht)]
  constructor
  · apply mul_lt_mul_of_pos_left _ two_pos
    exact (modeLog_summable b hm (hs.trans hst)).tsum_lt_tsum
      (fun i => h i) (i:=k) hk' (modeLog_summable b hm hs)
  have hi := log_integrable hm hs
  have hj := log_integrable hm (hs.trans hst)
  have H := integral_pos_of_integrable_nonneg_nonzero
    ((log_continuous _ _).sub (log_continuous _ _)) (hi.sub hj)
    (fun i => sub_nonneg.mpr (h i)) (sub_pos.mpr hk').ne'
  simp only [integral_sub hi hj] at H
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_pos.mp H) two_pos) (by positivity)

set_option maxHeartbeats 700000 in
theorem base_positive (hm : 0<m) (α : ℝ) : 0 < bulk m α 1 := by
  let x : V := (EuclideanSpace.basisFun (Fin 4) ℝ) 0
  have hx : ‖x‖ ≠ 0 := ((EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one 0).trans_ne one_ne_zero
  have hx' : 0 < modeLog m 1 x := log_pos (lt_add_of_pos_right _ (by positivity))
  have h := integral_pos_of_integrable_nonneg_nonzero (x:=x) (log_continuous m 1)
    (log_integrable hm zero_lt_one) (fun y => modeLog_nonneg m 1 y) hx'.ne'
  rw [bulk,one_rpow,sqrt_one]
  exact div_pos (mul_pos two_pos h) (by positivity)

theorem bulk_lower (hm : 0<m) (ha : 0<α) (hr : 0<r) (hr' : r≤1) :
    bulk m α 1 * ((r^α)^2)⁻¹ ≤ bulk m α r := by
  let s := sqrt (r^α)
  have hs : 0<s := sqrt_pos.mpr (rpow_pos_of_pos hr _)
  have hs' : s≤1 := sqrt_le_one.mpr (rpow_le_one hr.le hr' ha.le)
  have H (x : V) : modeLog m 1 (s • x) ≤ modeLog m s x := by
    unfold modeLog
    rw [norm_smul,Real.norm_of_nonneg hs.le,mul_pow,one_pow,mul_one,
      show -2*(s^2*‖x‖^2)=-2*s^2*‖x‖^2 by ring]
    apply log_le_log (by positivity)
    gcongr
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs.le hs')
  have hi := (integrable_comp_smul_iff volume (modeLog m 1) hs.ne').mpr (log_integrable hm zero_lt_one)
  have h := integral_mono hi (log_integrable hm hs) H
  rw [Measure.integral_comp_smul,finrank_euclideanSpace,Fintype.card_fin,abs_of_pos (by positivity),
    smul_eq_mul,show s^4=(r^α)^2 by rw [show s^4=(s^2)^2 by ring,sq_sqrt (rpow_nonneg hr.le _)]] at h
  rw [bulk,one_rpow,sqrt_one,bulk,div_mul_eq_mul_div,mul_assoc,mul_comm (∫ k, _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h two_pos.le) (by positivity)

theorem bulk_diverges (hm : 0<m) (ha : 0<α) :
    Tendsto (bulk m α) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun r : ℝ => (r^α)^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa [zero_rpow ha.ne'] using ((continuous_rpow_const ha.le).pow 2).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0<r) using pow_pos (rpow_pos_of_pos hr _) _
  refine tendsto_atTop_mono' _ ?_ ((tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop (base_positive hm α))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr using bulk_lower hm ha hr.1 hr.2.le

end UV.FixedShape
