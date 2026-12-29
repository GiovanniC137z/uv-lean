import UV.PhotonLimitCompareSheet

/-! The common time-zero mode and each fresh oscillator innovation reproduce both the within-half kernel and the cross-cut Maxwell kernel. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join

variable {k:ℝ} (hk:0<k)

def spine (s:ℝ):Signal:=exp (-k*s) • source hk 0
def fresh (s:ℝ):Signal:=source hk s - spine hk s

theorem spine_dot (s t:ℝ):⟪spine hk s,spine hk t⟫=exp (-k*(s+t))/(2*k):=by
  simp only [spine,real_inner_smul_left,real_inner_smul_right,green,sub_zero,
    abs_zero,mul_zero,exp_zero,mul_add,exp_add]
  ring

theorem fresh_dot {s t:ℝ} (a:0≤s) (b:0≤t):
    ⟪spine hk s,spine hk t⟫+⟪fresh hk s,fresh hk t⟫=
      exp (-k*|s-t|)/(2*k):=by
  simp only [fresh,inner_sub_left,inner_sub_right,spine,real_inner_smul_left,
    real_inner_smul_right,green,sub_zero,zero_sub,abs_neg,abs_of_nonneg a,
    abs_of_nonneg b,abs_zero,mul_zero,exp_zero]
  ring

theorem spine_cont:Continuous (spine hk):=
  (continuous_const.mul continuous_id).rexp.smul continuous_const

theorem fresh_cont:Continuous (fresh hk):=(source_cont hk).sub (spine_cont hk)

theorem fresh_zero:fresh hk 0=0:=by simp [fresh,spine]

end Join
end UV.PhotonLimit
