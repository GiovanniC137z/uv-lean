import UV.OpticalEndpointInfinitePolygon

/-! Exact root subtraction simultaneously in any finite set of transverse test slots, including integrals along each Wilson segment. The constant is the unmeasured value at the root, independent of the time and depth at that hop. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open ContinuousLoop

variable {N : ℕ} (x : ℕ→Spatial)

def segmentWave (p : M.Path) (t : ℝ) (k : Spatial) (ν : ℝ) (j : ℕ) (u : ℝ) :=
  M.plainT (p.val t) t k ν*phase k (chordPoint x j u)

theorem segment_root (p : M.Path) (t : ℝ) (k : Spatial) (ν : ℝ) (j : ℕ) :
    (∫ u in (0:ℝ)..1,M.rootedWave (p.val t) t k ν (x 0) (chordPoint x j u-x 0)) =
    (∫ u in (0:ℝ)..1,M.segmentWave x p t k ν j u)-
      (twoBandFrequencyBound ‖k‖ ν:ℂ)*phase k (x 0) := by
  have m : Continuous (M.segmentWave x p t k ν j) :=
    continuous_const.mul (segment_meas x j k)
  simp only [rootedWave,add_sub_cancel]
  change (∫ u in (0:ℝ)..1,M.segmentWave x p t k ν j u-_)=_
  rw [intervalIntegral.integral_sub (m.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero,one_smul]

theorem all_rooted (h : x N=x 0) {J : Type} [Fintype J]
    (w : J→UnitVector Spatial) (p : M.Path) (t : ℕ→ℝ) (k : J→Spatial) (ν : J→ℝ) :
    (∏ i,∑ j∈Finset.range N,ContinuousLoop.leg x (w i) j *
      ∫ u in (0:ℝ)..1,M.rootedWave (p.val (t j)) (t j) (k i) (ν i) (x 0)
        (chordPoint x j u-x 0)) =
    (∏ i,∑ j∈Finset.range N,ContinuousLoop.leg x (w i) j *
      ∫ u in (0:ℝ)..1,M.segmentWave x p (t j) (k i) (ν i) j u) := by
  simp_rw [M.segment_root]
  exact remove_constants x w h (fun i j=>∫ u in (0:ℝ)..1,
    M.segmentWave x p (t j) (k i) (ν i) j u)
      (fun i=>(twoBandFrequencyBound ‖k i‖ (ν i):ℂ)*phase (k i) (x 0))

end Model

end UV.OpticalMoment
