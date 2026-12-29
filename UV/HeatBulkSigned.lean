import UV.ZeroKuboRooted

/-! A signed permutation on any finite spin cell preserves the real determinant norm under conjugation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open Periodic FiniteHop Matrix
namespace Charge


variable {I:Type} [Fintype I] [DecidableEq I]
theorem signed_det (A B:Mat I) (f:Equiv.Perm I) (u:I→ℂ) (h:∀ i,u i*u i=1)
    (a:∀ i j,conj (A i j)=u i*B (f i) (f j)*u j):
    conj A.det=B.det:=by
  have m:(starRingEnd ℂ).mapMatrix A=diagonal u*(B.submatrix f f)*diagonal u:=by
    ext i j:1
    rw [mul_diagonal,diagonal_mul]
    exact a i j
  have d:(diagonal u).det*(diagonal u).det=1:=by
    rw [det_diagonal,←Finset.prod_mul_distrib]
    simp only [h,Finset.prod_const_one]
  rw [RingHom.map_det,m,det_mul,det_mul,det_submatrix_equiv_self,mul_right_comm,d,one_mul]

theorem signed_radial (A B:Mat I) (f:Equiv.Perm I) (u:I→ℂ) (h:∀ i,u i*u i=1)
    (a:∀ i j,conj (A i j)=u i*B (f i) (f j)*u j):
    radial A 1=radial B 1:=by
  have b:conj (1+A).det=(1+B).det:=by
    apply signed_det _ _ f u h
    intro i j
    simp only [Matrix.add_apply,map_add,a,mul_add,add_mul,Matrix.one_apply,f.injective.eq_iff]
    by_cases e:i=j
    · subst j;simp [h]
    simp [e]
  simp only [radial,compressedPencil,Complex.ofReal_one,one_smul,←b,Complex.norm_conj]

end Charge
end UV.HeatBulk
