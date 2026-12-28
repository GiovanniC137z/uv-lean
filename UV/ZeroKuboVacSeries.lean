import UV.ZeroKuboVacCycle

/-! An absolute bound uniform over every measurable set of phases, including the jointly measurable Gaussian currents. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)
  {J : Lines} (hj : phases J)

def radius (m σ g R L : ℝ) := capacity L R * ∑' k,price m σ g R k

include hs hg hR hj
theorem series_sum : Summable (fun k => contribution m σ g R L q (J k)) :=
  ((price_sum hs hg hR).mul_left (capacity L R)).of_norm_bounded
    (fun k => cycle_le hs hg hR L q (hj k))

theorem log_abs : |logAt m σ g R L q J| ≤ radius m σ g R L := by
  rw [logAt,abs_neg,←Real.norm_eq_abs,radius,←tsum_mul_left]
  have hh := (series_sum hs hg hR L q hj).norm
  exact (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum
    (fun k => cycle_le hs hg hR L q (hj k)) ((price_sum hs hg hR).mul_left _))

end UV.SlabPhoton.Vacuum
