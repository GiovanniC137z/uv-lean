import UV.MagneticConversionClusterDraw

/-! Turning off precisely the covariances across a specified split. No separation within either side is needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]


def mask (s:ι→Bool) (b:Bool):Cov ι:=Matrix.diagonal fun i=>if s i=b then 1 else 0

def cut (s:ι→Bool) (A:Cov ι):Cov ι:=
  mask s true*A*(mask s true)ᴴ+mask s false*A*(mask s false)ᴴ

omit [Fintype ι] in
theorem mask_h (s:ι→Bool) (b:Bool):(mask s b)ᴴ=mask s b:=by
  simp [mask]

theorem cut_entry (s:ι→Bool) (A:Cov ι) (i j:ι):
    cut s A i j=if s i=s j then A i j else 0:=by
  rw [cut,mask_h,mask_h,mask,mask,add_apply,mul_diagonal,mul_diagonal,diagonal_mul,diagonal_mul]
  cases s i <;> cases s j <;> simp

theorem Corr.cut {A:Cov ι} (a:Corr A) (s:ι→Bool):Corr (cut s A):=by
  refine ⟨(a.pos.mul_mul_conjTranspose_same _).add (a.pos.mul_mul_conjTranspose_same _),?_⟩
  intro i
  simp [cut_entry,a.diag]

def part (s:ι→Bool) (b:Bool) (t:Sample ι):Sample ι:=mask s b *ᵥ t

def mix (s:ι→Bool) (z:Sample ι × Sample ι):Sample ι:=part s true z.1+part s false z.2

@[fun_prop] theorem mix_cont (s:ι→Bool):Continuous (mix s):=by
  unfold mix part
  fun_prop

theorem mix_at (s:ι→Bool) (x y:Sample ι) (i:ι):
    mix s (x,y) i=if s i then x i else y i:=by
  unfold mix part mask
  simp only [Pi.add_apply,mulVec_diagonal]
  cases s i <;> simp

theorem part_dot (s:ι→Bool) (b:Bool) (t x:Sample ι):
    t ⬝ᵥ part s b x=part s b t ⬝ᵥ x:=by
  unfold part
  rw [dotProduct_mulVec,←mulVec_transpose,←conjTranspose_eq_transpose_of_trivial,mask_h]

theorem cut_quad (s:ι→Bool) (A:Cov ι) (t:Sample ι):
    t ⬝ᵥ (cut s A *ᵥ t)=(part s true t ⬝ᵥ (A *ᵥ part s true t))+
      (part s false t ⬝ᵥ (A *ᵥ part s false t)):=by
  simp only [cut,mask_h,add_mulVec,←mulVec_mulVec,dotProduct_add]
  exact congrArg₂ (·+·) (part_dot s true _ _) (part_dot s false _ _)


end Cluster
end UV.Conversion
