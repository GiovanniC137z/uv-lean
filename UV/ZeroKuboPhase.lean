import UV.ZeroKuboTorus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Exact finite Wilson differences at arbitrary phase. The symmetric difference gains two marks without any small phase assumption. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


def unit (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
theorem unit_size (x : ℝ) : ‖unit x‖=1 := Complex.norm_exp_ofReal_mul_I x
theorem unit_add (x y : ℝ) : unit (x+y)=unit x*unit y := by
  rw [unit,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem unit_lip (x : ℝ) : ‖unit x-1‖≤|x| := by
  let z := (x:ℂ)*Complex.I
  let f (t : ℝ) := Complex.exp ((t:ℂ)*z)
  have h (t : ℝ) : HasDerivAt f (f t*(1*z)) t :=
    ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const z).cexp
  have hs (t : ℝ) : ‖f t‖=1 := by
    unfold f
    rw [show (t:ℂ)*z=((t*x:ℝ):ℂ)*Complex.I by simp [z,mul_assoc]]
    exact unit_size _
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' (f:=f)
    (f':=fun t => f t*(1*z)) (C:=|x|) (fun t _ => (h t).hasDerivWithinAt)
    (fun t _ => by simp [hs,z])
  simpa [f,z,unit] using hh

theorem unit_second (x : ℝ) : ‖(unit x-1)+(unit (-x)-1)‖≤x^2 := by
  have he : unit x * unit (-x)=1 := by rw [←unit_add,add_neg_cancel];simp [unit]
  have h : (unit x-1)+(unit (-x)-1) = -((unit x-1)*(unit (-x)-1)) := by
    linear_combination he
  rw [h,norm_neg,norm_mul]
  apply (mul_le_mul (unit_lip _) (unit_lip _) (norm_nonneg _) (abs_nonneg _)).trans_eq
  rw [abs_neg,←pow_two,sq_abs]

end UV.SlabPhoton.Periodic
