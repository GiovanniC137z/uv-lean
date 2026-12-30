import UV.CriticalWilsonLogGram
import UV.CriticalWilsonLogDifferential

/-! The derivative of Q is the real trace pairing with the skew gradient. The trace is the full absolutely summable diagonal in the original basis. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


variable [DecidableEq I] {a b : HSKernel I}

theorem Skew.form (h : Skew a) (k : Skew b) :
    fderiv ℝ Q a b = 2*inner ℝ (a-correction a) b := by
  rw [h.derivative,slope,h.correction_trace,k.real_trace,inner_sub_left]
  ring

theorem Skew.pair (h : Skew a) (k : Skew b) :
    fderiv ℝ Q a b = 2*(inner ℂ (gradient a) b).re := by
  rw [h.derivative,slope,h.correction_trace,←pair_re,gradient_pair a k]
  ring

def diagonal (a b : HSKernel I) (j : I) :=
  ⟪modeBasis I j,((op a * X a * Ring.inverse (1+X a)).adjoint * op b) (modeBasis I j)⟫

omit [DecidableEq I] in
theorem Skew.trace (h : Skew a) (b : HSKernel I) :
    HasSum (diagonal a b) (inner ℂ (gradient a) b) := by
  have d := tr_diagonal (dagger (gradient a)) b
  have s (c : HSKernel I) : dagger (dagger c) = c := by
    ext ⟨i,j⟩
    exact starRingEnd_self_apply (c (i,j))
  rw [tr,s,dagger_op,h.gradient_op] at d
  exact d

theorem Skew.trace_derivative (h : Skew a) (k : Skew b) :
    fderiv ℝ Q a b = 2*(∑' j, diagonal a b j).re := by
  rw [(h.trace b).tsum_eq,h.pair k]


end UV.CriticalWilson.LogDeficit
