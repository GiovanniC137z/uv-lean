import UV.ZeroBeamAssignments
import UV.ZeroThermalPacket

/-! Extract the directed return bubble and the twice-marked contact with the correct physical Fourier displacement. -/

noncomputable section
open Matrix Filter UV.CellSpectrum UV.RelativeSoft UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders
open UV.WilsonCharge UV.FurtherCurvatureShell UV.SectorPlane UV.RelativeSoft.FlatPhoton
open scoped Matrix.Norms.L2Operator Topology Classical
namespace UV.ThermalTrace

set_option maxHeartbeats 1800000
local notation "V" => OSFourSpace
variable {D : ChordFrame} (C : CarrierCircle D) (n : ℕ) (s : Bool)
  (u : ConeUnitDirection) (hu : C.u = lockedUnit u) {σ : ℝ} (hs : 0 < σ) (m : ℝ)
local notation "Γ" => NormalReciprocalLattice D.reciprocal

include hs hu

theorem first_wave (i : Beam) (k : Γ) :
    propagator m σ (k : V) *
      chord σ (fun _ => C.u) (beams C n) (k+beams C n i) (oneChoice (opposite i)) =
    (transferVertex u 0 (fun _ : Fin 1 => 1) (beams C n i)).block m σ k := by
  rw [chord_form hs]
  have he : frequency (beams C n) (k+beams C n i) (oneChoice (opposite i)) = k := by
    rw [frequency,Fin.sum_univ_one]
    change k + beams C n i + beams C n (opposite i) = k
    rw [beams_opposite,add_neg_cancel_right]
  rw [he,hu]
  simp only [Vertex.block,transferVertex,Vertex.contact,zero_smul,one_smul,add_zero,
    Function.comp_def,oneChoice,Equiv.coe_fn_mk,beams_opposite,Submodule.coe_neg,neg_neg]

theorem second_wave (i : Beam) (k : Γ) :
    propagator m σ ((k+beams C n i:Γ):V) *
      chord σ (fun _ => C.u) (beams C n) k (oneChoice i) =
    (transferVertex u 1 (fun _ : Fin 1 => -1) (beams C n i)).block m σ k := by
  rw [chord_form hs,hu]
  have one (f : Fin (0+1) → V) : ∑ i,f i = f 0 := Fin.sum_univ_one f
  simp only [frequency,Fin.sum_univ_one,one,Vertex.block,transferVertex,Vertex.contact,
    neg_smul,one_smul,Submodule.coe_add,Function.comp_def,oneChoice,Equiv.coe_fn_mk,
    contactAverage,chordShift,zero_add,add_assoc]

theorem contact_wave (i : Beam) (k : Γ) :
    propagator m σ k *
      chord σ (fun _ => C.u) (beams C n) k (twoChoices (opposite i,i)) =
    (transferVertex u 0 ![1,-1] (beams C n i)).block m σ k := by
  rw [chord_form hs,hu]
  have he : frequency (beams C n) k (twoChoices (opposite i,i)) = k := by
    rw [frequency,Fin.sum_univ_two]
    change k + (beams C n (opposite i) + beams C n i) = k
    rw [beams_opposite,neg_add_cancel,add_zero]
  have hv : (fun j => -((beams C n (twoChoices (opposite i,i) j) : Γ):V)) =
      (fun j => ![(1:ℝ),-1] j • (beams C n i:V)) := by
    funext j
    fin_cases j <;> simp [twoChoices,beams_opposite]
  rw [he,hv]
  simp only [Vertex.block,transferVertex,Vertex.contact,zero_smul,add_zero,Function.comp_def]

end UV.ThermalTrace