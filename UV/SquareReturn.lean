import UV.SquareJacobian
import UV.SquareLoop

/-! Comparison of two independent evaluations. The closed four-hop moment gives exactly the leading term of the native continuum bubble with its direct contact. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



open UV.SquareMaxwell UV.HeatMaxwell
local instance planeMeasurable : MeasurableSpace UV.SectorPlane.EuclideanPlaneMomentum := borel _
local instance planeBorel : BorelSpace UV.SectorPlane.EuclideanPlaneMomentum := ⟨rfl⟩

def fourCoefficient (σ m : ℝ) :=
  -density (2*σ) 0 * (∫ z,T z*A12 z^2 ∂bridge σ 0)/σ^8/(4*m^4)

theorem four_exact {σ a : ℝ} (hs : 0<σ) (h : σ^2=2*a^2) (m : ℝ) :
    fourCoefficient σ m = 3*g4 a/(4*m^4) := by
  rw [fourCoefficient,closure_density h,mul_div_assoc,(square_moment hs).2.2]
  ring

theorem closed_soft {σ m a : ℝ} (hs : 0<σ) (h : σ^2=2*a^2) (hm : 0<m) (ha : 0<a)
    (e : ℝ) {readout : ℝ → ℝ} (hh : Tendsto readout (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun t : ℝ => e^2*((4/(2*π)^4)*(∫ k, heatWidthNativeResponse m a k t)*readout t)/t^2)
      (𝓝[≠] 0) (𝓝 (e^2*(fourCoefficient σ m + error m a))) ∧
    |error m a| ≤ 17/(1024*π^2*(m*a)^6) ∧ 0 < heatTransverseSoftCoefficient m a := by
  rw [four_exact hs h]
  exact square_response hm ha e hh

end UV.ClosedSquare
