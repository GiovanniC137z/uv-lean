import UV.OpticalEndpointLegs
import UV.OpticalEndpointVacuum

/-! The vacuum relative to the filled onsite slot differs from one by an absolutely summable majorant, even with a complex angular character. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m T : ℝ}

theorem area_nn (V : ℝ→ℂ) (ht : 0≤T) : 0≤area V T :=
  intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _

theorem area_mono (v : Continuous V) : Monotone (area V) :=
  monotone_of_hasDerivAt_nonneg (area_d v) fun _ => norm_nonneg _

theorem defect (hm : 0<m) (v : Continuous V) (ht : 0≤T) :
    ‖diagonal m V T-1‖≤exp (area V T)*area V T := by
  have q:=incoming_step (F:=y m V) (G:=fun t=>conj (V t)*x m V t) m 0 T 0
    (fun t=> by rw [add_comm]; exact dy m v t)
    ((link_ct v true).mul (continuous_iff_continuousAt.mpr (fun t=>(dx m v t).continuousAt)))
  rw [y_zero m v,decay_same,one_mul] at q
  have id0 (t : ℝ) : decay m 0 t=(exp (-(m*t)):ℂ) := by simp [decay]
  rw [id0] at q
  rw [diagonal,←q,show exp (area V T)*area V T =
    ∫ t in (0:ℝ)..T,exp (area V T)*‖V t‖ by rw [intervalIntegral.integral_const_mul];rfl]
  apply intervalIntegral.norm_integral_le_of_norm_le ht _ ((v.norm.intervalIntegrable _ _).const_mul _)
  filter_upwards with t h
  simp only [id0,norm_mul,RCLike.norm_conj]
  rw [mul_comm ‖V t‖,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (separation hm v h.1.le).le (norm_nonneg _)).trans ?_
  rw [←norm_mul]
  exact (vacuum_band hm v h.1.le).2.trans (exp_le_exp.mpr (area_mono v h.2))

end Flow

end UV.OpticalMoment
