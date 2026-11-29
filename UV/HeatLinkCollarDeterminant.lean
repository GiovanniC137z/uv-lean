import UV.HeatLinkVacuumProduct
import UV.ChargedCollarOperators

/-! The actual spin determinant at the charged lapse κr satisfies the
radial envelopes used in the sharp Friedrichs collar estimates. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open scoped Topology ENNReal
namespace UV.HeatLinkDeterminant

def radialVacuumLog (b : NormalReciprocalBasis) (m κ r : ℝ) :=
  2*(∑' k : NormalReciprocalLattice b, ENNReal.ofReal (modeLog m (sqrt (κ*r)) k)).toReal

theorem radialVacuumLog_measurable (b : NormalReciprocalBasis) (m κ : ℝ) :
    Measurable (radialVacuumLog b m κ) := by
  letI : Countable (NormalReciprocalLattice b) := inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  apply measurable_const.mul
  apply ENNReal.measurable_toReal.comp
  apply Measurable.ennreal_tsum
  intro k
  unfold modeLog
  fun_prop

theorem radialVacuumLog_eq (b : NormalReciprocalBasis) {m κ r : ℝ} (hm : 0<m) (hκ : 0<κ) (hr : 0<r) :
    radialVacuumLog b m κ r = freeLog b m (sqrt (κ*r)) := by
  simp only [radialVacuumLog,freeLog,← ENNReal.ofReal_tsum_of_nonneg (fun k : NormalReciprocalLattice b => modeLog_nonneg m (sqrt (κ*r)) k)
    (modeLog_summable b hm (sqrt_pos.mpr (mul_pos hκ hr))), ENNReal.toReal_ofReal (tsum_nonneg (fun _ => modeLog_nonneg ..))]

theorem radialVacuumLog_asymptotic (b : NormalReciprocalBasis) {m κ : ℝ} (hm : 0<m) (hκ : 0<κ) :
    Tendsto (fun r => radialVacuumLog b m κ r / logWeight 1 r) (𝓝[>] 0)
      (𝓝 (π^2/(12*cellVolume b)/κ^2)) := by
  let c := -log (2*m^2*κ)
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hσ : Tendsto (fun r : ℝ => sqrt (κ*r)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (hid.const_mul κ).sqrt, (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r from self_mem_nhdsWithin).mono (fun r hr => sqrt_pos.mpr (mul_pos hκ hr))⟩
  have hden : Tendsto (fun r : ℝ => 1-log r) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.mpr
    intro a
    exact (tendsto_log_nhdsGT_zero.eventually_le_atBot (1-a)).mono fun _ hi => by linarith
  have hrat : Tendsto (fun r : ℝ => 1+(c-1)/(1-log r)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := c-1)).div_atTop hden)
  have H := (((free_log_asymptotic b hm).comp hσ).mul (hrat.pow 3)).div_const (κ^2)
  simp only [one_pow,mul_one] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,(depthLog_tendsto hm |>.comp hσ).eventually_gt_atTop 0] with r hr hL
  have hd : 0 < 1-log r := by linarith [log_nonpos hr.1.le hr.2.le]
  have hs := sq_sqrt (mul_pos hκ hr.1).le
  have he : depthLog m (sqrt (κ*r)) = c-log r := by
    rw [depthLog,hs,←mul_assoc,one_div,log_inv,log_mul (by positivity) hr.1.ne']; dsimp [c]; ring
  have hl : c-log r≠0 := he ▸ ne_of_gt hL
  rw [radialVacuumLog_eq b hm hκ hr.1]
  change (sqrt (κ*r)^4/(depthLog m (sqrt (κ*r)))^3*freeLog b m (sqrt (κ*r))) *
    (1+(c-1)/(1-log r))^3/κ^2 = _
  rw [he,show sqrt (κ*r)^4=(sqrt (κ*r)^2)^2 by ring,hs,logWeight]
  field_simp [hκ.ne',hr.1.ne',hd.ne',hl]
  ring

/-- Upper and lower determinant bounds on the full unit interval. The
small-radius limit fixes the power of the logarithm. Positivity of a
nonzero reciprocal mode supplies the lower bound on the compact part. -/
theorem radialVacuumLog_envelopes (b : NormalReciprocalBasis) {m κ : ℝ} (hm : 0<m) (hκ : 0<κ) :
    ∃ a d : ℝ, 0<a ∧ 0<d ∧ ∀ r ∈ Ioc 0 1,
      logWeight d r ≤ radialVacuumLog b m κ r ∧ radialVacuumLog b m κ r ≤ logWeight a r := by
  let Q := fun r => radialVacuumLog b m κ r
  let K := π^2/(12*cellVolume b)/κ^2
  have hK : 0<K := by have := cellVolume_pos b; dsimp [K]; positivity
  have lim := radialVacuumLog_asymptotic b hm hκ
  have ev := (lim.eventually_const_lt (show K/2<K by linarith)).and (lim.eventually_lt_const (show K<2*K by linarith))
  obtain ⟨δ,hδ,hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ev
  let s := min δ 1
  have hs : 0<s := lt_min hδ zero_lt_one
  have hs₁ : s≤1 := min_le_right ..
  have hp {r : ℝ} (hr : r∈Ioc 0 1) : 1 ≤ logWeight 1 r := by
    simpa [logWeight] using logWeight_anti (A := 1) zero_le_one hr.1 hr.2 le_rfl
  have hQ {r t : ℝ} (hr : 0<r) (hrt : r≤t) : Q t ≤ Q r := by
    rw [show Q t = _ from radialVacuumLog_eq b hm hκ (hr.trans_le hrt),
      show Q r = _ from radialVacuumLog_eq b hm hκ hr]
    exact freeLog_antitone b hm (sqrt_pos.mpr (mul_pos hκ hr))
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrt hκ.le))
  have hp₁ : 0<Q 1 := by rw [show Q 1 = _ from radialVacuumLog_eq b hm hκ zero_lt_one]; exact freeLog_pos b hm (sqrt_pos.mpr (by positivity))
  have hsW := zero_lt_one.trans_le (hp ⟨hs,hs₁⟩)
  let d := min (K/2) (Q 1/logWeight 1 s)
  let a := max (2*K) (Q s)
  have hd : 0<d := lt_min (by positivity) (div_pos hp₁ hsW)
  have ha : 0<a := (by positivity : 0<2*K).trans_le (le_max_left ..)
  have hmul (A r : ℝ) : logWeight A r = A*logWeight 1 r := by unfold logWeight; ring
  refine ⟨a,d,ha,hd,fun r hr => ?_⟩
  rw [hmul d,hmul a]
  change d*_ ≤ Q r ∧ Q r ≤ a*_
  have hw := zero_lt_one.trans_le (hp hr)
  by_cases hsmall : r≤s
  · have h := hb (show r∈Ioc 0 δ from ⟨hr.1,hsmall.trans (min_le_left ..)⟩)
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) hw.le).trans ((lt_div_iff₀ hw).mp h.1).le,
      ((div_lt_iff₀ hw).mp h.2).le.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hw.le)⟩
  · have hsr := (lt_of_not_ge hsmall).le
    have hW := logWeight_anti (A := 1) zero_le_one hs hsr hr.2
    have hd' : d*logWeight 1 s ≤ Q 1 := (le_div_iff₀ hsW).mp (min_le_right ..)
    have hc := hQ hr.1 hr.2
    have hu := hQ hs hsr
    exact ⟨(mul_le_mul_of_nonneg_left hW hd.le).trans (hd'.trans hc),
      (hu.trans (le_max_right ..)).trans (le_mul_of_one_le_right ha.le (hp hr))⟩

end UV.HeatLinkDeterminant
