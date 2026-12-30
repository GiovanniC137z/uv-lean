import UV.CriticalWilsonLogProduct
import UV.CriticalWilsonLogSkew

/-! Regularized determinant ratios at an arbitrary skew base point. The logarithm is used only on nonzero determinants. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


variable {a b : HSKernel I}

theorem Skew.factor (h : Skew a) (b : HSKernel I) :
    a + times (R a) b + times (op a) (times (R a) b) = a+b := by
  apply injective
  simp only [map_add,times_op]
  rw [add_assoc,←one_add_mul,←mul_assoc,h.right,one_mul]

variable [DecidableEq I]

theorem Skew.ratio (h : Skew a) (b : HSKernel I) :
    hsDet a * hsDet (times (R a) b) =
      hsDet (a+b) * Complex.exp (tr a (times (R a) b)) := by
  rw [det_product,h.factor]

theorem Skew.ne (h : Skew a) : hsDet a ≠ 0 := by
  have d := h.ratio (-a)
  rw [add_neg_cancel,zero_det,one_mul] at d
  intro l
  rw [l,zero_mul] at d
  exact Complex.exp_ne_zero _ d.symm

def Q (a : HSKernel I) := ‖a‖^2 - 2*log ‖hsDet a‖

theorem Q_nn (a : HSKernel I) : 0 ≤ Q a := by
  by_cases z : hsDet a = 0
  · simp [Q,z]
  have u := Real.log_le_log (norm_pos_iff.mpr z) (hs_det_bound a)
  rw [log_exp] at u
  unfold Q
  linarith only [u]

theorem Skew.log_ratio (h : Skew a) (p : hsDet (a+b) ≠ 0) :
    log ‖hsDet (a+b)‖ = log ‖hsDet a‖ + log ‖hsDet (times (R a) b)‖ -
      (tr a (times (R a) b)).re := by
  have e := h.ratio b
  have y : hsDet (times (R a) b) ≠ 0 := by
    intro t
    exact mul_ne_zero p (Complex.exp_ne_zero _) (e.symm.trans (by rw [t,mul_zero]))
  have d := congrArg (fun z : ℂ => Real.log ‖z‖) e
  dsimp only at d
  rw [norm_mul,norm_mul,Complex.norm_exp,Real.log_mul (norm_ne_zero_iff.mpr h.ne)
    (norm_ne_zero_iff.mpr y),Real.log_mul (norm_ne_zero_iff.mpr p) (exp_pos _).ne',
    Real.log_exp] at d
  linarith


end UV.CriticalWilson.LogDeficit
