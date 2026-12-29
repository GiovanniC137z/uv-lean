import UV.MagneticConversionClusterRoot

/-! Entrywise square-root stability, including degenerate blocks of any size. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]


omit [DecidableEq ι] in
theorem row_square {A:Cov ι} (a:Aᴴ=A) (i j:ι):
    (A i j)^2≤(A*A) j j:=by
  rw [show A*A=Aᴴ*A by rw [a]]
  simp only [mul_apply,conjTranspose_apply,star_trivial,←sq]
  exact Finset.single_le_sum (f:=fun k=>(A k j)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ _)

omit [DecidableEq ι] in
theorem one_square (A:Cov ι) (i:ι):
    (A i i)^2≤trace (Aᴴ*A):=by
  rw [sum_squares]
  exact le_trans (Finset.single_le_sum (f:=fun k=>(A k i)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ _))
    (Finset.single_le_sum (f:=fun k=>∑ j,(A j k)^2)
      (fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.mem_univ i))

theorem root_entry {A:Cov ι} (h:A.PosSemidef) (d:∀ i,A i i=1) (i j:ι):
    |CFC.sqrt A i j|≤1:=by
  have a:=row_square (root_positive A).1.eq i j
  rw [root_squared h,d] at a
  exact le_of_sq_le_sq (by simpa using a) (by norm_num)

theorem root_holder {A B:Cov ι} (a:A.PosSemidef) (b:B.PosSemidef)
    {ε:ℝ} (p:0≤ε) (h:∀ i j,|A i j-B i j|≤ε^2) (i j:ι):
    |CFC.sqrt A i j-CFC.sqrt B i j|≤(1+Fintype.card ι:ℝ)*ε:=by
  let D:=CFC.sqrt A-CFC.sqrt B
  have hd:Dᴴ=D:=by
    unfold D
    rw [conjTranspose_sub,(root_positive A).1.eq,(root_positive B).1.eq]
  have s:=hilbert_schmidt (root_positive A) (root_positive B)
  dsimp only at s
  rw [root_squared a,root_squared b,sum_squares (A-B)] at s
  have ub:(∑ i,∑ j,((A-B) j i)^2) ≤ (Fintype.card ι:ℝ)^2 * ε^4:=by
    calc
      _ ≤ ∑ _i:ι,∑ _j:ι,(ε^2)^2:=by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro l _
        simpa using pow_le_pow_left₀ (abs_nonneg _) (h l k) 2
      _ = _ := by simp; ring
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [Even.pow_abs (by exact ⟨2,rfl⟩ : Even 4)]
  change (D i j)^4≤_
  have k:=row_square hd i j
  calc
    _ = ((D i j)^2)^2:=by ring
    _ ≤ ((D*D) j j)^2:=pow_le_pow_left₀ (sq_nonneg _) k 2
    _ ≤ _ := (one_square (D*D) j).trans (s.trans ((mul_le_mul_of_nonneg_left ub (by norm_num)).trans
      (by rw [←mul_assoc,mul_pow]; gcongr; apply sub_nonneg.mp; ring_nf; positivity)))


end Cluster
end UV.Conversion
