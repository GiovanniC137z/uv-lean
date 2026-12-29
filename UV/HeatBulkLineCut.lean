import UV.HeatBulkLinePair

/-! The finite spin trace with the intermediate momentum cut imposed only on the bubble. -/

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

def nextMode (i : Bool) (k : TorusMode) :=
  (momentum D).symm (momentum D k + beams C i)

def cutoff (q : Finset TorusMode) (m σ : ℝ) (i : Bool) (k : TorusMode) :=
  if k ∈ q then contactTerm m σ u (beams C i) (D.mom k) -
    (if nextMode C i k ∈ q then bubbleTerm m σ u (beams C i) (D.mom k) else 0)
  else 0

variable (q : Finset TorusMode)

theorem keep_return (i : Bool) (k : TorusMode) (z : ℂ) :
    (∑ j : q, if momentum D k + beams C i = carriers D q j then z else 0) =
      if nextMode C i k ∈ q then z else 0 := by
  have he (j : q) : momentum D k + beams C i = carriers D q j ↔ nextMode C i k = j.val :=
    (Equiv.symm_apply_eq (e:=momentum D)).symm
  simp_rw [he]
  change (∑ j ∈ q.attach, if nextMode C i k = j.val then z else 0) = _
  rw [Finset.sum_attach q (fun j => if nextMode C i k = j then z else 0),Finset.sum_ite_eq]

include hs hu in
theorem cut_trace :
    responseTrace D q (fun _ => C.u) (beams C) (weights s) m σ =
      ∑ i : Bool, (1/2:ℂ) * ∑' k, cutoff C u q m σ i k := by
  have eq (i : Bool) : (∑' k, cutoff C u q m σ i k) =
      ∑ k : q, (contactTerm m σ u (beams C i) (D.mom k.val) -
        if nextMode C i k.val ∈ q then bubbleTerm m σ u (beams C i) (D.mom k.val) else 0) := by
    rw [tsum_eq_sum (f:=cutoff C u q m σ i) (s:=q) (fun k hk => if_neg hk),← Finset.sum_attach]
    exact Finset.sum_congr rfl fun k _ => if_pos k.property
  simp_rw [eq,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [spin_trace,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [beam_pair C s u hu hs,beam_loop C s u hu hs]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (j : q) (i : Bool) =>
    if carriers D q k + beams C i = carriers D q j then
      (1/2:ℂ) * bubbleTerm m σ u (beams C i) (carriers D q k) else 0),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show carriers D q k = momentum D k.val from rfl,keep_return,
    momentum_value,mul_sub,mul_ite,mul_zero]

end Soft.Line
end UV.HeatBulk
