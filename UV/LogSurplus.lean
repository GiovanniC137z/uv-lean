import UV.LogCorrection

/-! Shift from the mass-dependent logarithm to log(1/r). Every coefficient strictly below three times the leading coefficient is allowed in the lower estimate. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



def ell (r : ℝ) := -log r

theorem ell_top : Tendsto ell (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero

def liftRatio (D W c x : ℝ) :=
  (D*(x+c)^3+(x+c)^2*(3*D*log (x+c)-W)-D*x^3)/(x^2*log x)

theorem ratio_limit (D W c : ℝ) : Tendsto (liftRatio D W c) atTop (𝓝 (3*D)) := by
  have h : Tendsto (fun x : ℝ => (x+c)/x) atTop (𝓝 1) := by
    have h0 := tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℝ))
    have H := h0.add ((tendsto_const_nhds (x:=c)).div_atTop tendsto_id)
    rw [add_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [id_eq]
    field_simp
  have hl : Tendsto (fun x => log (x+c)/log x) atTop (𝓝 1) := by
    have H := ((h.log one_ne_zero).div_atTop Real.tendsto_log_atTop).add_const 1
    rw [zero_add] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ),eventually_gt_atTop (-c)] with x hx hx'
    have h0 : 0<x := by linarith
    rw [log_div (by linarith) h0.ne']
    field_simp [(log_pos hx).ne']
    ring
  have hb := ((((h.pow 2).add h).add_const 1).const_mul (D*c)).div_atTop Real.tendsto_log_atTop
  have hq := hb.add ((h.pow 2).mul
    ((hl.const_mul (3*D)).sub ((tendsto_const_nhds (x:=W)).div_atTop Real.tendsto_log_atTop)))
  simp only [one_pow,mul_one,one_mul,sub_zero,zero_add] at hq
  apply hq.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have h0 : 0<x := by linarith
  unfold liftRatio
  field_simp [(log_pos hx).ne']
  ring

theorem shifted_log (hm : 0<m) (hk : 0<κ) (hr : 0<r) :
    depthLog m (sqrt (κ*r)) = ell r + -log (2*m^2*κ) := by
  rw [depthLog,sq_sqrt (by positivity),←mul_assoc,one_div,log_inv,log_mul
    (by positivity) hr.ne',ell]
  ring

theorem surplus (b : NormalReciprocalBasis) (hm : 0<m) (hk : 0<κ) {B : ℝ}
    (hB : B < 3*leading b κ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      leading b κ*(ell r)^3+B*(ell r)^2*log (ell r) ≤ r^2*radialVacuumLog b m κ r := by
  have H := (ratio_limit (leading b κ) (costLoss b κ) (-log (2*m^2*κ))).comp ell_top
  filter_upwards [radial_gain b hm hk,H.eventually_const_lt hB,ell_top.eventually_gt_atTop 1,
    self_mem_nhdsWithin] with r h hl he (hr : 0<r)
  simp only [Function.comp_def,liftRatio] at hl
  rw [lt_div_iff₀ (mul_pos (sq_pos_of_pos (zero_lt_one.trans he)) (log_pos he))] at hl
  simp only [shifted_log hm hk hr] at h
  linarith only [h.1,hl]

theorem physical_lower (b : NormalReciprocalBasis) {Ω : ℝ}
    (hv : Ω*cellVolume b=(2*π)^4) (hm : 0<m) (hk : 0<κ) :
    let D := Ω/(192*π^2*κ^2)
    ∀ B < 3*D, ∀ᶠ r in 𝓝[>] (0:ℝ),
      (D*(ell r)^3+B*(ell r)^2*log (ell r))/r^2 ≤ radialVacuumLog b m κ r := by
  have hc := cellVolume_pos b
  have he : Ω/(192*π^2*κ^2)=leading b κ := by
    unfold leading
    field_simp
    linarith only [hv]
  intro D B hB
  unfold D at *
  rw [he] at hB
  filter_upwards [surplus b hm hk hB,self_mem_nhdsWithin] with r hr (hr' : 0<r)
  rwa [he,div_le_iff₀' (by positivity)]

end UV.LogProfile
