import UV.PairDiracClosed

/-! A one-incidence closed vertex is forced to have zero transfer.
Its complete integral is identically zero at every positive time,
so that omitting one-leg loops is exact. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem zero_mark (x : Data ι) (i : ι) (h : transfers x i=0) :
    lengthAt x i=0 := by
  have e := transfer_length x i
  rw [h,norm_zero] at e
  exact abs_eq_zero.mp e.symm

theorem one_point (d : ℕ) (L m t : ℝ) (x : Data ι) (i : ι)
    (h : (∑ j∈({i} : Finset ι),transfers x j)=0) :
    charged d L m {i} x t=0 := by
  rw [Finset.sum_singleton] at h
  obtain ⟨A,_,e⟩ := closed_rows ({i} : Finset ι)
  rw [charged,(e x t).2,Finset.prod_singleton,zero_mark x i h,mul_zero,zero_smul,smul_zero]

end UV.PairPlane.Diagonal
