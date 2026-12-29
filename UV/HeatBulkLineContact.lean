import UV.HeatBulkLineAssignments

/-! The marked return at fixed loop momentum with the physical displacement. -/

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

include hs hu

theorem first_wave (i : Bool) (k : Γ) :
    propagator m σ (k : V) *
      chord σ (fun _ => C.u) (beams C) (k+beams C i) (oneChoice (opposite i)) =
    (transferVertex u 0 (fun _ : Fin 1 => 1) (beams C i)).block m σ k := by
  rw [chord_form hs]
  have he : frequency (beams C) (k+beams C i) (oneChoice (opposite i)) = k := by
    rw [frequency,Fin.sum_univ_one]
    change k + beams C i + beams C (opposite i) = k
    rw [beams_opposite,add_neg_cancel_right]
  rw [he,hu]
  simp only [Vertex.block,transferVertex,Vertex.contact,zero_smul,one_smul,add_zero,
    Function.comp_def,oneChoice,Equiv.coe_fn_mk,beams_opposite,Submodule.coe_neg,neg_neg]

theorem second_wave (i : Bool) (k : Γ) :
    propagator m σ ((k+beams C i:Γ):V) *
      chord σ (fun _ => C.u) (beams C) k (oneChoice i) =
    (transferVertex u 1 (fun _ : Fin 1 => -1) (beams C i)).block m σ k := by
  rw [chord_form hs,hu]
  have one (f : Fin (0+1) → V) : ∑ i,f i = f 0 := Fin.sum_univ_one f
  simp only [frequency,Fin.sum_univ_one,one,Vertex.block,transferVertex,Vertex.contact,
    neg_smul,one_smul,Submodule.coe_add,Function.comp_def,oneChoice,Equiv.coe_fn_mk,
    contactAverage,chordShift,zero_add,add_assoc]

theorem contact_wave (i : Bool) (k : Γ) :
    propagator m σ k *
      chord σ (fun _ => C.u) (beams C) k (twoChoices (opposite i,i)) =
    (transferVertex u 0 ![1,-1] (beams C i)).block m σ k := by
  rw [chord_form hs,hu]
  have he : frequency (beams C) k (twoChoices (opposite i,i)) = k := by
    rw [frequency,Fin.sum_univ_two]
    change k + (beams C (opposite i) + beams C i) = k
    rw [beams_opposite,neg_add_cancel,add_zero]
  have hv : (fun j => -((beams C (twoChoices (opposite i,i) j) : Γ):V)) =
      (fun j => ![(1:ℝ),-1] j • (beams C i:V)) := by
    funext j
    fin_cases j <;> simp [twoChoices,beams_opposite]
  rw [he,hv]
  simp only [Vertex.block,transferVertex,Vertex.contact,zero_smul,add_zero,Function.comp_def]

end Soft.Line
end UV.HeatBulk
