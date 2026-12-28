import UV.OpticalEndpointRatio

/-! Backward column from the empty onsite boundary. The sewing determinant is constant, including at coincident visits. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m T t : ℝ} {V : ℝ→ℂ}

def turn (T : ℝ) (V : ℝ→ℂ) (s : ℝ) := conj (V (T-s))

theorem turn_ct (T : ℝ) (v : Continuous V) : Continuous (turn T V) :=
  continuous_star.comp (v.comp (continuous_const.sub continuous_id))

def a (m T : ℝ) (V : ℝ→ℂ) (s : ℝ) := x m (turn T V) (T-s)
def b (m T : ℝ) (V : ℝ→ℂ) (s : ℝ) := y m (turn T V) (T-s)

theorem da (m T : ℝ) (v : Continuous V) (s : ℝ) :
    HasDerivAt (a m T V) (m*a m T V s-conj (V s)*b m T V s) s := by
  have h := (dx m (turn_ct T v) (T-s)).scomp s ((hasDerivAt_id' s).const_sub T)
  change HasDerivAt (a m T V)
    ((-(1:ℝ)) • (-(m:ℂ)*a m T V s+turn T V (T-s)*b m T V s)) s at h
  have e : turn T V (T-s)=conj (V s) := by rw [turn,sub_sub_cancel]
  rw [e,neg_one_smul,neg_add,neg_mul,neg_neg,←sub_eq_add_neg] at h
  exact h

theorem db (m T : ℝ) (v : Continuous V) (s : ℝ) :
    HasDerivAt (b m T V) (-V s*a m T V s-m*b m T V s) s := by
  have h := (dy m (turn_ct T v) (T-s)).scomp s ((hasDerivAt_id' s).const_sub T)
  change HasDerivAt (b m T V)
    ((-(1:ℝ)) • (conj (turn T V (T-s))*a m T V s+(m:ℂ)*b m T V s)) s at h
  have e : conj (turn T V (T-s))=V s := by rw [turn,sub_sub_cancel,starRingEnd_self_apply]
  rw [e,neg_one_smul,neg_add,←neg_mul,←sub_eq_add_neg] at h
  exact h

def wronskian (m T : ℝ) (V : ℝ→ℂ) (s : ℝ) :=
  x m V s*a m T V s+y m V s*b m T V s

theorem dw (m T : ℝ) (v : Continuous V) (s : ℝ) :
    HasDerivAt (wronskian m T V) 0 s := by
  convert ((dx m v s).mul (da m T v s)).add ((dy m v s).mul (db m T v s)) using 1
  ring

theorem constant_w (m T : ℝ) (v : Continuous V) (s : ℝ) :
    wronskian m T V s=y m V T := by
  have e : wronskian m T V s=wronskian m T V T :=
    is_const_of_deriv_eq_zero (fun u=>(dw m T v u).differentiableAt)
      (fun u=>(dw m T v u).deriv) s T
  rw [e,wronskian,a,b,sub_self,x_zero _ (turn_ct T v),y_zero _ (turn_ct T v),
    mul_zero,mul_one,zero_add]

theorem W_ne (hm : 0<m) (v : Continuous V) (hT : 0≤T) :
    y m V T ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (separation hm v hT))

theorem cost_turn (T : ℝ) (V : ℝ→ℂ) : accum (turn T V) T=accum V T := by
  simp only [accum,turn,Complex.norm_conj]
  rw [intervalIntegral.integral_comp_sub_left (fun s=>‖V s‖^2),sub_self,sub_zero]

end Flow

end UV.OpticalMoment
