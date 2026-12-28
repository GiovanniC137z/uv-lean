import UV.ZeroBeamPair

/-! Only the intermediate momentum of the bubble feels the second finite cut. The contact needs one cut. -/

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

def nextMode (i : Beam) (k : TorusMode) :=
  (momentum D).symm (momentum D k + beams C n i)

def cutoff (q : Finset TorusMode) (m σ : ℝ) (i : Beam) (k : TorusMode) :=
  if k ∈ q then contactTerm m σ u (beams C n i) (D.mom k) -
    (if nextMode C n i k ∈ q then bubbleTerm m σ u (beams C n i) (D.mom k) else 0)
  else 0

variable (q : Finset TorusMode)

theorem keep_return (i : Beam) (k : TorusMode) (z : ℂ) :
    (∑ j : q, if momentum D k + beams C n i = carriers D q j then z else 0) =
      if nextMode C n i k ∈ q then z else 0 := by
  have he (j : q) : momentum D k + beams C n i = carriers D q j ↔ nextMode C n i k = j.val :=
    (Equiv.symm_apply_eq (e:=momentum D)).symm
  simp_rw [he]
  change (∑ j ∈ q.attach, if nextMode C n i k = j.val then z else 0) = _
  rw [Finset.sum_attach q (fun j => if nextMode C n i k = j then z else 0),Finset.sum_ite_eq]

include hs hu in
theorem cut_trace :
    responseTrace D q (fun _ => C.u) (beams C n) (weights s) m σ =
      ∑ i : Beam, (1/4:ℂ) * ∑' k, cutoff C n u q m σ i k := by
  have eq (i : Beam) : (∑' k, cutoff C n u q m σ i k) =
      ∑ k : q, (contactTerm m σ u (beams C n i) (D.mom k.val) -
        if nextMode C n i k.val ∈ q then bubbleTerm m σ u (beams C n i) (D.mom k.val) else 0) := by
    rw [tsum_eq_sum (f:=cutoff C n u q m σ i) (s:=q) (fun k hk => if_neg hk),← Finset.sum_attach]
    exact Finset.sum_congr rfl fun k _ => if_pos k.property
  simp_rw [eq,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [spin_trace,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [beam_pair C n s u hu hs,beam_loop C n s u hu hs]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (j : q) (i : Beam) =>
    if carriers D q k + beams C n i = carriers D q j then
      (1/4:ℂ) * bubbleTerm m σ u (beams C n i) (carriers D q k) else 0),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show carriers D q k = momentum D k.val from rfl,keep_return,
    momentum_value,mul_sub,mul_ite,mul_zero]

end UV.ThermalTrace