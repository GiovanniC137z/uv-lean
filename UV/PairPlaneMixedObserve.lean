import UV.PairPlaneMixedRepresent
import UV.PairPlaneMixedExpansion

/-! The algebraic square-free jet computes the trace coefficient of the actual ordered heat evolution, uniquely under evaluation on complex amplitudes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def readout (k : Momentum) : SpinRow →ₗ[ℂ] ℂ :=
  Diagonal.trace.toLinearMap.comp (LinearMap.proj k)

theorem exact_coefficient (P : Modes n) (u : Fin (j+1) → ℝ) (k : Momentum) :
    ∃ p : Poly n, (∀ z, MvPolynomial.eval z p = readout k (propagation P z j u)) ∧
      MvPolynomial.coeff (order n) p = readout k (top P u) := by
  obtain ⟨p,hp,hq⟩ := represents_propagation P j u (readout k)
  exact ⟨p,hp,by rw [← power_full]; exact hq _⟩

theorem readout_modes (a : Axes n) (q : Wave n) (u : Fin (j+1) → ℝ) (k : Momentum) :
    readout k (top (modes a q) u) =
      MvPolynomial.coeff (order n) (series a q 1 u k (fun _ => 1)) := by
  obtain ⟨p,hp,hc⟩ := exact_coefficient (modes a q) u k
  have he : p = series a q 1 u k (fun _ => 1) := by
    apply MvPolynomial.funext
    intro z
    rw [hp,propagation_eq,evaluate_series]
    rfl
  rw [←he,hc]

end UV.PairPlane.Rooted
