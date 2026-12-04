import UV.ExpandedRadialOperatorRegularity

/-! The continuous representative of the actual Green image satisfies
the inhomogeneous differential equation and represents that L² vector. -/

noncomputable section

open Set MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology

namespace UV.ExpandedRadialOperator

theorem greenResponse_realization {c : ℝ} (hc : 0 < c) (f : RealRadialL2) :
    regularRadial (greenResponse c f) (greenResponse_continuous hc f) = greenOperator hc f := by
  apply Lp.ext
  filter_upwards [regularRadial_coe (greenResponse c f) (greenResponse_continuous hc f),
    greenOperator_coe hc f] with r hr hs
  exact hr.trans hs.symm

theorem greenResponse_differential_equation {c : ℝ} (hc : 0 < c)
    (f : ℝ → ℝ) (hf : Continuous f) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (greenResponse c (regularRadial f hf)) (greenGradient c f r) r ∧
      HasDerivAt (greenGradient c f)
        (potential (3*c) r * greenResponse c (regularRadial f hf) r - f r) r := by
  have hW (x : ℝ) (hx : x ∈ Ioo 0 1) :
      greenResponse c (regularRadial f hf) x = greenApplied c f x :=
    greenResponse_at_continuous hc _ f hf (regularRadial_coe f hf) hx
  constructor
  · apply (green_solves hc f hf hr).1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact hW x hx
  · rw [hW r hr]
    exact (green_solves hc f hf hr).2

end UV.ExpandedRadialOperator
