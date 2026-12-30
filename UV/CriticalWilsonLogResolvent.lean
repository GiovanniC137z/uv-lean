import UV.CriticalWilsonLogSkew
import UV.CriticalWilsonLogTrace

/-! Resolve the trace factor before pairing with the variation. The skew part is selected only on skew directions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


def correction (a : HSKernel I) : HSKernel I := times (R a) a

variable {a b : HSKernel I}

theorem Skew.correction_op (h : Skew a) : op (correction a) = 1-R a := by
  have u := h.left
  rw [mul_add,mul_one] at u
  rw [correction,times_op]
  exact eq_sub_of_add_eq' u

theorem Skew.commute (h : Skew a) : op a * R a = R a * op a := by
  have d := h.left
  have e := h.right
  rw [mul_add,mul_one] at d
  rw [add_mul,one_mul] at e
  exact add_left_cancel (e.trans d.symm)

theorem Skew.correction_trace (h : Skew a) (b : HSKernel I) :
    tr a (times (R a) b) = tr (correction a) b := by
  apply tr_ext
  rw [correction,times_op,times_op,←mul_assoc,h.commute]

theorem pair_re (a b : HSKernel I) : inner ℝ a b = (inner ℂ a b).re := by
  have c : ‖a+b‖^2 = ‖a‖^2 + 2*(inner ℂ a b).re + ‖b‖^2 :=
    @norm_add_sq ℂ _ _ _ _ a b
  linarith only [c,norm_add_sq_real a b]

theorem Skew.real_trace (k : Skew b) (a : HSKernel I) :
    (tr a b).re = -inner ℝ a b := by
  rw [tr_comm,tr,k.dag,inner_neg_left,Complex.neg_re,
    pair_re,← inner_conj_symm]
  rfl

theorem real_tr (a b : HSKernel I) :
    inner ℝ (dagger a) b = (tr a b).re := by
  rw [pair_re]
  rfl

def gradient (a : HSKernel I) : HSKernel I :=
  a - (1/2 : ℝ) • (correction a - dagger (correction a))

theorem gradient_pair (a : HSKernel I) (k : Skew b) :
    inner ℝ (gradient a) b = inner ℝ a b + (tr (correction a) b).re := by
  rw [gradient,inner_sub_left,real_inner_smul_left,inner_sub_left,real_tr,k.real_trace]
  ring


end UV.CriticalWilson.LogDeficit
