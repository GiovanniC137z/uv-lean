import UV.LocalNormalHeatSpatial
import UV.LocalNormalCompose
import UV.LocalNormalLapse

/-! The Schwinger heat shift can be arbitrarily large. After scaling by its polynomial cost, the estimate is uniform. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace Jet
variable (j : Jet)

def liftK (N:ℕ) (s:ℝ) (z:S) (t:ℝ):ℝ:=
  ((1+‖z‖)^N/(1+|s|)^(N+1))*j.K z (t+|s|)

theorem lift_diff (N:ℕ) (s:ℝ) (z:S) {t:ℝ} (h:0<t):
    HasDerivAt (j.liftK N s z)
      (((1+‖z‖)^N/(1+|s|)^(N+1))*deriv (j.K z) (t+|s|)) t:=by
  have a:=(j.derivative z (show 0<t+|s| by positivity)).differentiableAt
  exact (a.hasDerivAt.comp (h:=fun t=>t+|s|) t ((hasDerivAt_id' t).add_const |s|)
    |>.const_mul _ |>.congr_deriv (by simp))

theorem lift_control (N:ℕ) (s:ℝ) (z:S) {B t:ℝ} (h:0<t) (p:t≤B):
    ‖j.liftK N s z t‖+‖deriv (j.liftK N s z) t‖≤
    H N*(1+B)^(N+1)*(1+t⁻¹)^4:=by
  have a:=Hpos N
  have b:=h.trans_le p
  rw [(j.lift_diff N s z h).deriv,liftK,norm_mul,norm_mul,←mul_add,
    Real.norm_of_nonneg (by positivity:0≤(1+‖z‖)^N/(1+|s|)^(N+1)),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  refine (j.spatial N z (by positivity)).trans ?_
  have e:1+(t+|s|)≤(1+B)*(1+|s|):=by nlinarith [abs_nonneg s]
  have q:=inv_anti₀ h (le_add_of_nonneg_right (abs_nonneg s))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add (le_refl 1) q) 4) a) (pow_le_pow_left₀ (by positivity) e (N+1))
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow];ring

theorem lift_tame {ι α:Type} [Fintype ι] {u:Sample ι→ℝ} (h:Window u)
    (N:ℕ) (s:α→ℝ) (z:α→S):
    Tame (fun r x=>(j.liftK N (s r) (z r) (u x):ℂ)):=by
  apply h.compose (fun r=>j.liftK N (s r) (z r))
  · intro r;exact measurable_const.mul (j.measurable_K measurable_const
      (measurable_id.add_const _))
  · exact fun _ _ a=>(j.lift_diff _ _ _ a).differentiableAt
  exact fun B p=>⟨_,4,mul_nonneg (Hpos N) (by positivity),
    fun _ _ a b=>j.lift_control _ _ _ a b⟩

end Jet
end UV.LocalNormal
