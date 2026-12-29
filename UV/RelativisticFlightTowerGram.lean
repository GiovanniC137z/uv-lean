import UV.OpticalEndpointBundleNonempty
import UV.OpticalEndpointBundlePositive
import UV.OpticalEndpointBundleBinet

/-! The diagonal interface determinant starts with the empty minor. Every other term is a limit of sums of squared absolute values. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower

theorem mixed_one {H J:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Countable J] [DecidableEq J] (d:HilbertBasis J ℂ H) (A:H→L[ℂ]H)
    (a:Summable (fun i=>‖A (d i)‖^2)):
    1≤(mixed d A A).re:=by
  have v (s:Finset J):Magnetic.positive (gramMinor d A A s):=by
    refine positive_closure (fun t=>?_) (gram_step_limit d A A s)
    rw [gram_matrix,gram_rows]
    refine positive_sum _ _ fun j _=>?_
    rw [Complex.mul_conj]
    exact ⟨Complex.normSq_nonneg _,Complex.ofReal_im _⟩
  have f:=positive_closure (fun t=>positive_sum _ _ (fun i _=>v i)) (nonempty_limit d A A a a)
  exact sub_nonneg.mp f.1

end Tower

end Model

end UV.OpticalMoment
