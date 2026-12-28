import UV.PairDiracScale

/-! Exact four-dimensional change of variables for the fixed-time
unrooted coefficient. Only the representation after diagonal
subtraction is asserted to have a jointly integrable absolute value. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℝ} (S : Finset ι)

def unscaled (d : ℕ) (L m : ℝ) (x : Data ι) (t : ℝ) (p : Momentum) :=
  timeBill d S.card L m t • chargeRow S x t (Real.sqrt t • p)

theorem physical_row (d : ℕ) (L m : ℝ) (x : Data ι) (ht : 0<t) :
    Integrable (unscaled S d L m x t) ∧
    (∫ p,unscaled S d L m x t p)=charged d L m S x t := by
  obtain ⟨_,_,h⟩ := closed_rows S
  have hi := (integrable_comp_smul_iff volume (chargeRow S x t)
    (Real.sqrt_pos.mpr ht).ne').mpr (h x t).1
  refine ⟨hi.smul (timeBill d S.card L m t),?_⟩
  unfold unscaled
  rw [integral_smul,Measure.integral_comp_smul_of_nonneg volume _ _ (hR:=Real.sqrt_nonneg _),
    smul_smul,charged]
  have he : Real.sqrt t ^ Module.finrank ℝ Momentum=t^2 := by
    rw [finrank_euclideanSpace_fin,show 4=2*2 from rfl,pow_mul,Real.sq_sqrt ht.le]
  rw [he,timeBill,massWeight,physicalCost,div_eq_mul_inv _ (t^2)]

end UV.PairPlane.Diagonal
