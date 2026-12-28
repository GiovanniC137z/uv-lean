import UV.PairDiracRepairGreen

/-! Differentiate inside each open time chamber, leaving the discontinuity as an explicit boundary jump. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre) (T : ℝ)

def branch (z : Bool) := if z then ret p T else adv p T

theorem slide_left (z : Bool) (t u s : ℝ) :
    evol p (t-u) * branch p T z u s = branch p T z t s := by
  cases z
  · exact (pull_left p T t u s).2
  · exact (pull_left p T t u s).1

theorem slide_right (z : Bool) (t u s : ℝ) :
    branch p T z t u * evol p (u-s) = branch p T z t s := by
  cases z
  · change adv p T t u * _ = adv p T t s
    rw [adv,adv,neg_mul,smul_mul_assoc,mul_assoc _ (evol p (T-u)),←evol_add,
      show T-u+(u-s)=T-s by ring]
  · change ret p T t u * _ = ret p T t s
    rw [ret,ret,smul_mul_assoc,mul_assoc _ (evol p (-u)),←evol_add,
      show -u+(u-s) = -s by ring]

theorem branch_first (z : Bool) (t s : ℝ) :
    HasDerivAt (fun x => branch p T z x s) (-(generator p * branch p T z t s)) t := by
  have h := ((evol_step p (t-t)).scomp (h := fun x => x-t) t ((hasDerivAt_id' t).sub_const t)).mul_const
    (branch p T z t s)
  simpa only [Function.comp_def,slide_left,sub_self,evol_zero,one_smul,mul_one,neg_mul] using h

theorem branch_second (z : Bool) (t s : ℝ) :
    HasDerivAt (fun x => branch p T z t x) (branch p T z t s * generator p) s := by
  have h := ((evol_step p (s-s)).scomp s ((hasDerivAt_id' s).const_sub s)).const_mul
    (branch p T z t s)
  simpa only [Function.comp_def,slide_right,sub_self,evol_zero,neg_smul,one_smul,
    mul_one,neg_neg] using h

theorem product_step (r : Fibre) (b d : Bool) (t s u : ℝ) :
    HasDerivAt (fun x => branch p T b t x * branch r T d x s)
      (branch p T b t u * (generator p - generator r) * branch r T d u s) u := by
  have hv := (branch_second p T b t u).fun_mul (branch_first r T d u s)
  simpa only [mul_add,add_mul,mul_assoc,mul_neg,neg_mul,sub_eq_add_neg] using hv

end UV.FixedShell
