import UV.HeatBulkLineBase

/-! The one-step transfer and twice-marked contact for a signed external pair. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open Matrix UV.CellSpectrum UV.RelativeSoft UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders
open UV.WilsonCharge UV.FurtherCurvatureShell UV.SectorPlane UV.NextCurvatureLaw
open UV.ThermalTrace
open scoped Matrix.Norms.L2Operator Classical
namespace Soft.Line
local notation "V" => OSFourSpace
variable {D : ChordFrame} (C : Ray D) (s : Bool)
  (u : ConeUnitDirection) (hu : C.u = lockedUnit u) {σ : ℝ} (hs : 0 < σ) (m : ℝ)
local notation "Γ" => NormalReciprocalLattice D.reciprocal

def oneChoice : Bool ≃ (Fin 1 → Bool) where
  toFun i _ := i
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun j => congrArg f (Fin.eq_zero j).symm

def twoChoices : Bool × Bool ≃ (Fin 2 → Bool) where
  toFun i := ![i.1,i.2]
  invFun f := (f 0,f 1)
  left_inv _ := rfl
  right_inv f := by funext j; fin_cases j <;> rfl

theorem step_sum (k j : Γ) (σ : ℝ) :
    hop σ (fun _ => C.u) (beams C) (weights s) 1 k j =
      ∑ i : Bool, if j + beams C i = k then
        weights s i • chord σ (fun _ => C.u) (beams C) j (oneChoice i) else 0 := by
  rw [hop,←oneChoice.sum_comp]
  simp only [frequency,Fin.sum_univ_one,Fin.prod_univ_one]
  rfl

theorem diagonal_sum (k : Γ) (σ : ℝ) :
    hop σ (fun _ => C.u) (beams C) (weights s) 2 k k =
      ∑ i : Bool, (1/2:ℂ) • chord σ (fun _ => C.u) (beams C) k
        (twoChoices (opposite i,i)) := by
  rw [hop,←twoChoices.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (j : Bool) : frequency (beams C) k (twoChoices (j,i)) = k ↔ j = opposite i := by
    rw [frequency,Fin.sum_univ_two]
    change k + (beams C j + beams C i) = k ↔ _
    rw [add_eq_left,add_eq_zero_iff_eq_neg,←beams_opposite]
    exact (beams_injective C).eq_iff
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,if_true,Fin.prod_univ_two]
  congr 1
  exact (mul_comm _ _).trans (weights_pair s i)

theorem allowed (k j : Γ) (σ : ℝ) (hn : ¬ ∃ i, k + beams C i = j) :
    hop σ (fun _ => C.u) (beams C) (weights s) 1 j k = 0 := by
  rw [step_sum]
  exact Finset.sum_eq_zero fun i _ => if_neg (fun h => hn ⟨i,h⟩)

theorem one_wave (k : Γ) (σ : ℝ) (i : Bool) :
    hop σ (fun _ => C.u) (beams C) (weights s) 1 (k + beams C i) k =
      weights s i • chord σ (fun _ => C.u) (beams C) k (oneChoice i) := by
  rw [step_sum]
  simp only [add_right_inj,(beams_injective C).eq_iff,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

end Soft.Line
end UV.HeatBulk
