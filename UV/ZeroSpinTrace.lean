import UV.ZeroHessianLimit

/-! Trace on complete spin cuts. The two first marks carry both momentum indices, including the boundary indicator. -/

noncomputable section
open Matrix Filter UV.MaxwellTranslation UV.CellSpectrum UV.RelativeSoft UV.HeatLinkMarks
open UV.WilsonCharge UV.BoundedHop UV.FurtherCurvatureShell UV.SectorPlane UV.ChargeGrowth
open UV.HeatLinkMarks.ElectricOrders
open scoped Matrix.Norms.Frobenius Topology ContDiff
namespace UV.ThermalTrace

set_option maxHeartbeats 1800000
variable (D : ChordFrame) (q : Finset TorusMode) {σ m : ℝ} (hs : 0 < σ)
  (F : UV.BoundedHop.Field) (hp : LatticePeriodic D.basis F.A)
  (ha : ContDiff ℝ ∞ F.A) (hm : 0 < m)

variable {I : Type} [Fintype I] (u : I → UnitVector OSFourSpace)
  (p : I → NormalReciprocalLattice D.reciprocal) (a : I → ℂ)
  (m σ : ℝ)

local notation "Γ" => NormalReciprocalLattice D.reciprocal

def step (l : ℕ) (k j : Γ) : DiracMatrix :=
  propagator m σ k * hop σ u p a l k j

theorem step_entry (l : ℕ) (i j : Carrier q) :
    (inverseBlock m σ (carriers D q) * contact D q u p a σ l) i j =
      step D u p a m σ l (carriers D q i.2) (carriers D q j.2) i.1 j.1 := by
  simp only [inverseBlock,contact,step,Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonal_apply,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

def loop (n : ℕ) (k : Γ) := (step D u p a m σ n k k).trace

def pair (k j : Γ) := (step D u p a m σ 1 k j * step D u p a m σ 1 j k).trace

theorem spin_trace :
    responseTrace D q u p a m σ = (∑ k : q, loop D u p a m σ 2 (carriers D q k)) -
      ∑ k : q, ∑ j : q, pair D u p a m σ (carriers D q k) (carriers D q j) := by
  let A := fun l => inverseBlock m σ (carriers D q) * contact D q u p a σ l
  change (A 2).trace - (A 1 * A 1).trace = _
  congr 1
  · rw [Matrix.trace,Fintype.sum_prod_type,Finset.sum_comm]
    simp only [Matrix.diag,A,step_entry,loop,Matrix.trace]
  · rw [Matrix.trace,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [A,step_entry,pair,Matrix.trace,Matrix.diag]
    simp only [Matrix.mul_apply]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end UV.ThermalTrace