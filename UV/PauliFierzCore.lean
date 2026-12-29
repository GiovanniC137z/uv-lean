import UV.PauliFierzMajor
import UV.PauliFierzCost
import UV.PauliFierzPickComplex

/-! Realize the symmetric core in the Hilbert space, quotienting null sets only after the pointwise identities have been formed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {N:ℕ} {a C:ℝ} {f g:Wave}

theorem Major.roof_le (u:Major N a C f) (x:Config) :
    ‖f x‖≤C*roof N a x := by
  unfold roof
  split
  · exact u.bd x
  · rename_i h;rw [u.zero x (lt_of_not_ge h),norm_zero,mul_zero]

theorem Major.square (u:Major N a C f) (x:Config) :
    ‖f x‖^2≤C^2*roof N (a+a) x := by
  have e:roof N (a+a) x=roof N a x^2:=by
    unfold roof;split
    · exact (tail_mul ..).symm.trans (sq _).symm
    · simp
  rw [e,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (u.roof_le x) _

theorem Major.mem (u:Major N a C f) (h:0<a) (m:Measurable f) : MemLp f 2 fock := by
  apply (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr
  refine ((roof_int N (add_pos h h)).1.const_mul (C^2)).mono'
    (m.norm.pow_const (2:ℕ)).aestronglyMeasurable (.of_forall fun x=>?_ )
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact u.square x

theorem Test.mem (u:Test f):MemLp f 2 fock:=by
  obtain ⟨m,_,_,_,_,a,h⟩:=u
  exact h.mem a m

def vec (f:Wave) : Ambient:=by
  classical
  exact if m:MemLp f 2 fock then m.toLp f else 0

theorem Test.rep (u:Test f) : ⇑(vec f)=ᵐ[fock] f := by
  rw [vec,dif_pos u.mem]
  exact u.mem.coeFn_toLp

theorem vec_zero : vec 0=0 :=by
  apply Lp.ext
  exact test_zero.rep.trans (Lp.coeFn_zero ℂ 2 fock).symm

theorem Test.plus (u:Test f) (v:Test g) : vec (f+g)=vec f+vec g:=by
  apply Lp.ext
  filter_upwards [(u.add v).rep,Lp.coeFn_add (vec f) (vec g),u.rep,v.rep] with x a b c d
  rw [a,b,Pi.add_apply,Pi.add_apply,c,d]

theorem Test.scale (u:Test f) (z:ℂ) : vec (z • f)=z • vec f:=by
  apply Lp.ext
  filter_upwards [(u.smul z).rep,Lp.coeFn_smul z (vec f),u.rep] with x a b c
  simp [a,b,c]

theorem Test.minus (u:Test f) (v:Test g) : vec (f-g)=vec f-vec g := by
  simpa only [neg_one_smul,sub_eq_add_neg] using (u.plus (v.smul (-1))).trans
    (congrArg (vec f+·) (v.scale (-1)))

end UV.PauliFierz
