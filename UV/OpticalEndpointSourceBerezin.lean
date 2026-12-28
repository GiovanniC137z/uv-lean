import UV.OpticalEndpointSourceArrows

/-! One owner determinant for all copies together. The Euclidean sign is evaluated on the actual four-spin owner set. Adding an onsite or time block does not add a determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open Matrix UV.DiracArrow
namespace SourceArrow

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I]

def action (D : Matrix K K ℂ) (J : I→Jet K) :=
  quadraticAction K D+∑ i,(J i).density

def total (D : Matrix K K ℂ) (J : I→Jet K) := D+∑ i,(J i).kernel

theorem one_action (D : Matrix K K ℂ) (J : I→Jet K) :
    action D J=quadraticAction K (total D J) := by
  simp only [action,Jet.density_eq,total]
  exact ((mixed_bilinear_add D (∑ i,(J i).kernel) (barVector K) (columnVector K)).trans
    (congrArg (_+·) (mixed_bilinear_sum (fun i=>(J i).kernel) (barVector K) (columnVector K)))).symm

theorem real_action (D : Matrix K K ℂ) (J : I→Jet K) (h : (total D J).IsHermitian) :
    ownerRealPart K (action D J)=quadraticAction K (total D J) := by
  rw [one_action]
  exact owner_real_part_of_self_adjoint _ _ (quadratic_action_self_adjoint K _ h)

theorem one_determinant (D : Matrix (K × Fin 4) (K × Fin 4) ℂ)
    (J : I→Jet (K × Fin 4)) (e : Fin (Fintype.card (K × Fin 4)) ≃ (K × Fin 4)) :
    SectorPlane.orderedBerezinIntegral _
      (ownerReindex e (IsNilpotent.exp (-action D J)))=(total D J).det := by
  rw [one_action,←quadratic_action_neg,berezin_reindexed_exp_quadratic,
    ChargedDirichlet.finite_berezin_eq_det,Matrix.det_neg,Fintype.card_prod,
    Fintype.card_fin,Nat.mul_comm _ 4,pow_mul]
  norm_num

end SourceArrow

end UV.OpticalMoment
