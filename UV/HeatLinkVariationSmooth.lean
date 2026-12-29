import UV.HeatLinkVariationKernel
import UV.HeatBulkHessian

/-! All directional derivatives are ordinary derivatives of the log of the unexpanded real determinant. In particular its second central quotient converges at every smooth real background. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Variation

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton UV.SlabPhoton.Periodic
open UV.RelativeSoft.Chord UV.BoundedHop
variable {a m R : ℝ} {hr : 0 < R} {b : Frame}
variable (F B : Connection b) (e : ℝ) (ha : 0 < a)

open UV.WilsonCharge UV.CellSpectrum
def potential (m : ℝ) (t : ℝ) := logAt ha e m (shift F B t)
def second (m : ℝ) := deriv (deriv (potential F B e ha m)) 0

theorem smooth_weight :
    ContDiff ℝ ∞ (fun t => weightAt ha e m (shift F B t)) := by
  let A := entries F B e ha (blockBasis (position b)) m
  have w : ContDiff ℝ ∞ (fun t => (weightAt ha e m (shift F B t) : ℂ)) := by
    have ht : ContDiff ℝ ∞ (A 0) :=
      (iterated_family A (mark_derivative F B e ha _ m)).1
    have j (t : ℝ) : (weightAt ha e m (shift F B t):ℂ) = restoredHS (A 0 (e*t)) := by
      rw [exact_weight,show A 0 (e*t)=_ from original F B e ha _ m t]
    simp_rw [j]
    exact (smooth_restored_weight ht).1.comp (contDiff_const.mul contDiff_id)
  exact Complex.reCLM.contDiff.comp w

theorem smooth : ContDiff ℝ ∞ (potential F B e ha m) :=
  (smooth_weight F B e ha).log fun t => (weight_pos ha e m (shift F B t)).ne'

def difference (m : ℝ) (t : ℝ) :=
  potential F B e ha m t + potential F B e ha m (-t) - 2 * potential F B e ha m 0

theorem ratio : Tendsto (fun t => difference F B e ha m t / t^2) (𝓝[≠] (0:ℝ))
    (𝓝 (second F B e ha m)) := by
  simpa only [one_mul,one_pow,difference,second] using
    Volume.quadratic_charge (smooth (m:=m) F B e ha) 1


end UV.HeatBulk.Variation
