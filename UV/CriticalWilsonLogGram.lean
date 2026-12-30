import UV.CriticalWilsonLogResolvent

/-! On the skew locus the projected logarithmic gradient is exactly M X (1 + X)⁻¹, where X = M* M. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


def X (a : HSKernel I) : Op I := star (op a) * op a

variable {a : HSKernel I}

theorem Skew.gram (h : Skew a) :
    1+X a = (1+op a)*star (1+op a) ∧ 1+X a = star (1+op a)*(1+op a) := by
  have d : star (op a) = -op a := h
  rw [X,star_add,star_one,d]
  constructor <;> noncomm_ring

theorem Skew.positive_unit (h : Skew a) : IsUnit (1+X a) := by
  rw [h.gram.2]
  exact h.unit.1.star.mul h.unit.1

theorem Skew.rotate (h : Skew a) :
    (op (correction a) - op (dagger (correction a))) * (1+X a) = op a + op a := by
  have r : R a * (1+X a) = 1-op a := by
    rw [h.gram.1,←mul_assoc,h.left,one_mul,star_add,star_one,
      show star (op a) = -op a from h,sub_eq_add_neg]
  have s : star (R a) * (1+X a) = 1+op a := by
    rw [h.gram.2,←mul_assoc,←star_mul,h.right,star_one,one_mul]
  have eq : op (dagger (correction a)) = star (op (correction a)) := dagger_op _
  rw [eq,h.correction_op,star_sub,star_one,sub_mul,sub_mul,sub_mul,r,s]
  abel

theorem Skew.gradient_op (h : Skew a) :
    op (gradient a) = op a * X a * Ring.inverse (1+X a) := by
  let v := (1/2 : ℝ) • (correction a - dagger (correction a))
  have e : v + v = correction a - dagger (correction a) := by
    unfold v
    rw [←add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  have w : op v * (1+X a) = op a := by
    have u := h.rotate
    rw [←map_sub,←e,map_add,add_mul] at u
    rw [←two_smul ℝ,←two_smul ℝ] at u
    have p := congrArg (fun T : Op I => (1/2:ℝ) • T) u
    simpa only [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] using p
  change op (a-v) = _
  have d : op (a-v) * (1+X a) = op a * X a := by
    rw [map_sub,sub_mul,w,mul_add,mul_one,add_sub_cancel_left]
  rw [←d,mul_assoc,Ring.mul_inverse_cancel _ h.positive_unit,mul_one]


end UV.CriticalWilson.LogDeficit
