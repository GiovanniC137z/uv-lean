import UV.ZeroKuboVacCoordinates
import UV.ZeroKuboVacLinkBudget

/-! Exact Parseval sum in the carrier variable, followed by the exponential lattice summability for each finite polygon. No uniform pointwise bound in the polygon is assumed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R a : ℝ} (hr : 0<R) (ha : 0<a)
theorem clock_sum (f : Signal) :
    HasSum (fun j => ⟪clockBasis j,f⟫^2) (‖f‖^2) := by
  have h := clockBasis.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  exact h.congr_fun fun j => by rw [real_inner_comm f,sq]

include hr ha
theorem leg_sum (w : Wind) (x y : Step) (j : Port) :
    Summable (fun k => ‖linkSource hr a w x y k j‖^2) := by
  rcases j with ⟨r,_|l⟩
  · exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun k => vertical_le x y k R a r)
      ((tariff_sum hr ha 2 (Or.inr rfl)).mul_left _)
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun k => horizontal_le hr x y (push R w x y) k a (r,l))
    ((tariff_sum hr ha 1 (Or.inl rfl)).mul_left _)

theorem row_sum (w : Wind) (x y : Step) :
    Summable (fun i => row hr a w x y i ^2) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  have ht (k : Mode) (j : Port) := clock_sum (linkSource hr a w x y k j)
  refine ⟨fun k => (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun j => (ht k j).summable,(hasSum_fintype _).summable⟩,?_⟩
  have h : Summable (fun k => ∑ j, ‖linkSource hr a w x y k j‖^2) :=
    summable_sum fun j _ => leg_sum hr ha w x y j
  apply h.congr
  intro k
  have hi : Summable (fun i : Port × Tone => row hr a w x y (k,i)^2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun j => (ht k j).summable,(hasSum_fintype _).summable⟩
  rw [hi.tsum_prod,tsum_fintype]
  exact Finset.sum_congr rfl fun j _ => (ht k j).tsum_eq.symm

theorem feature_sum {k : ℕ} (P : Path k) :
    Summable (fun i => feature hr a P i ^2) := by
  let r := fun j => row hr a (P.1 j) (P.2 j) (P.2 (finRotate _ j))
  have hh : Summable (fun i => ∑ j,r j i^2) := summable_sum fun j _ => row_sum hr ha _ _ _
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => sum_square (fun j => r j i)) (hh.mul_left _)

end UV.SlabPhoton.Vacuum
