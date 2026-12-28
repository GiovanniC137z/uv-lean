import UV.ZeroBeamContact
import UV.ZeroSpinTrace

/-! Both first-mark orderings and the direct contact. The frequency sum is over the four signed characters of the real profile. -/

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

theorem return_pair (i : Beam) (k : Γ) :
    pair D (fun _ => C.u) (beams C n) (weights s) m σ k (k+beams C n i) =
      (1/4:ℂ) * bubbleTerm m σ u (beams C n i) k := by
  have hx := one_wave C n s (k+beams C n i) σ (opposite i)
  rw [beams_opposite,add_neg_cancel_right] at hx
  rw [pair,step,step,hx,one_wave,mul_smul_comm,mul_smul_comm,
    first_wave C n u hu hs,second_wave C n u hu hs,smul_mul_assoc,mul_smul_comm,
    smul_smul,mul_comm (weights s (opposite i)),weights_pair,trace_smul]
  rfl

theorem beam_pair (k j : Γ) :
    pair D (fun _ => C.u) (beams C n) (weights s) m σ k j =
      ∑ i : Beam, if k + beams C n i = j then
        (1/4:ℂ) * bubbleTerm m σ u (beams C n i) k else 0 := by
  by_cases h : ∃ i, k + beams C n i = j
  · obtain ⟨i,rfl⟩ := h
    simp only [return_pair C n s u hu hs,add_right_inj,(beams_injective C n).eq_iff,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · rw [Finset.sum_eq_zero (fun i _ => if_neg (fun he => h ⟨i,he⟩)),pair,step,step,
      allowed C n s k j σ h,mul_zero,mul_zero,trace_zero]

theorem beam_loop (k : Γ) :
    loop D (fun _ => C.u) (beams C n) (weights s) m σ 2 k =
      ∑ i : Beam, (1/4:ℂ) * contactTerm m σ u (beams C n i) k := by
  rw [loop,step,diagonal_sum,Finset.mul_sum,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,contact_wave C n u hu hs,Matrix.trace_smul]
  rfl

end UV.ThermalTrace