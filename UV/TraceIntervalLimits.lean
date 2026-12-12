import UV.TraceIntervalInverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Massless residue and ultraviolet leading coefficient. -/
noncomputable section
namespace UV.TraceInterval
open Real Matrix Filter Set
open scoped Matrix Topology

variable {L : ℝ}

theorem massless_residue (hL:0<L) (v:Endpoints) :
    Tendsto (fun k=>k^2*covariance L k v) (𝓝[>] (0:ℝ)) (𝓝 ((v 0+v 1)^2)) := by
  have x : Tendsto (fun k:ℝ=>L*k) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((continuous_const (y:=L)).mul continuous_id).continuousWithinAt
        (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact mul_pos hL hk
  have s : Tendsto (fun t:ℝ=>t⁻¹*sinh t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [smul_eq_mul,zero_add,sinh_zero,sub_zero,cosh_zero] using
      (hasDerivAt_sinh 0).tendsto_slope_zero_right
  have c := (continuous_cosh.tendsto 0).comp (x.mono_right nhdsWithin_le_nhds)
  rw [cosh_zero] at c
  have q := ((c.const_mul (v 0^2+v 1^2)).add_const (2*v 0*v 1)).div
    (s.comp x) one_ne_zero
  rw [div_one,mul_one,show v 0^2+v 1^2+2*v 0*v 1=(v 0+v 1)^2 by ring] at q
  apply q.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have kp : 0<k := hk
  simp only [Pi.div_apply,Function.comp_apply]
  rw [endpoint_covariance hL kp]
  field_simp

theorem ultraviolet_coefficient (hL:0<L) (v:Endpoints) :
    Tendsto (fun k=>k*covariance L k v) atTop (𝓝 (L*(v 0^2+v 1^2))) := by
  have x : Tendsto (fun k:ℝ=>exp (-(L*k))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hL))
  let A := v 0^2+v 1^2
  let B := 2*v 0*v 1
  have q := (((((x.pow 2).const_add 1).const_mul A).add (x.const_mul (2*B))).div
    ((x.pow 2).const_sub 1) (by norm_num)).const_mul L
  norm_num at q
  apply q.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  rw [endpoint_covariance hL hk]
  have sn : sinh (L*k) ≠ 0 := (sinh_pos_iff.mpr (mul_pos hL hk)).ne'
  have hs : 1-exp (-(L*k))^2=2*exp (-(L*k))*sinh (L*k) := by
    rw [sinh_eq,exp_neg];field_simp
  have hc : 1+exp (-(L*k))^2=2*exp (-(L*k))*cosh (L*k) := by
    rw [cosh_eq,exp_neg];field_simp
  rw [hs,hc]
  unfold A B
  field_simp

end UV.TraceInterval
