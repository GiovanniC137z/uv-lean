import UV.HeatBulkLineContact

/-! The bubble and contact contributions from both signs of a real mode. -/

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

theorem return_pair (i : Bool) (k : Γ) :
    pair D (fun _ => C.u) (beams C) (weights s) m σ k (k+beams C i) =
      (1/2:ℂ) * bubbleTerm m σ u (beams C i) k := by
  have hx := one_wave C s (k+beams C i) σ (opposite i)
  rw [beams_opposite,add_neg_cancel_right] at hx
  rw [pair,step,step,hx,one_wave,mul_smul_comm,mul_smul_comm,
    first_wave C u hu hs,second_wave C u hu hs,smul_mul_assoc,mul_smul_comm,
    smul_smul,mul_comm (weights s (opposite i)),weights_pair,trace_smul]
  rfl

theorem beam_pair (k j : Γ) :
    pair D (fun _ => C.u) (beams C) (weights s) m σ k j =
      ∑ i : Bool, if k + beams C i = j then
        (1/2:ℂ) * bubbleTerm m σ u (beams C i) k else 0 := by
  by_cases h : ∃ i, k + beams C i = j
  · obtain ⟨i,rfl⟩ := h
    simp only [return_pair C s u hu hs,add_right_inj,(beams_injective C).eq_iff,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · rw [Finset.sum_eq_zero (fun i _ => if_neg (fun he => h ⟨i,he⟩)),pair,step,step,
      allowed C s k j σ h,mul_zero,mul_zero,trace_zero]

theorem beam_loop (k : Γ) :
    loop D (fun _ => C.u) (beams C) (weights s) m σ 2 k =
      ∑ i : Bool, (1/2:ℂ) * contactTerm m σ u (beams C i) k := by
  rw [loop,step,diagonal_sum,Finset.mul_sum,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,contact_wave C u hu hs,Matrix.trace_smul]
  rfl

end Soft.Line
end UV.HeatBulk
