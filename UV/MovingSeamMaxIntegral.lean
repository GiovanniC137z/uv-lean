import UV.MovingSeamMaxDeterministic

/-! Define the weighted increment by integration by parts. This definition only uses the ordinary integral of a continuous function. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
namespace Weight
variable (h : Weight T)

def primitive (u : ℝ → ℝ) (t : ℝ) :=
  h.h t * u t - h.h 0 * u 0 - ∫ r in (0:ℝ)..t, h.d r * u r

def approx (m : ℕ) (u : ℝ → ℝ) := sumIncr (atNode T m h.h) (atNode T m u)

theorem continuous_primitive {u : ℝ → ℝ} (hu : Continuous u) : Continuous (h.primitive u) :=
  ((h.continuous.mul hu).sub continuous_const).sub
    (intervalIntegral.continuous_primitive (fun a b => (h.smooth.mul hu).intervalIntegrable a b) 0)

theorem increment {u : ℝ → ℝ} (hu : Continuous u) (x y : ℝ) :
    h.primitive u y - h.primitive u x =
      h.h y*u y - h.h x*u x - ∫ r in x..y, h.d r * u r := by
  have hm := h.smooth.mul hu
  have hI := intervalIntegral.integral_add_adjacent_intervals
    (hm.intervalIntegrable (μ:=volume) 0 x) (hm.intervalIntegrable x y)
  unfold primitive
  linarith only [hI]

theorem local_error {u : ℝ → ℝ} (hu : Continuous u) (x y : ℝ) :
    h.h x * (u y-u x) - (h.primitive u y - h.primitive u x) =
      ∫ r in x..y, h.d r * u r - h.d r * u y := by
  rw [h.increment hu,intervalIntegral.integral_sub ((h.smooth.mul hu).intervalIntegrable _ _)
    ((h.smooth.mul continuous_const).intervalIntegrable _ _),intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h.diff r) (h.smooth.intervalIntegrable _ _)]
  ring

theorem difference {u : ℝ → ℝ} (hu : Continuous u) (m k : ℕ) :
    h.approx m u k - h.primitive u (stamp T m false k) =
      ∑ i ∈ Finset.range k, ∫ r in (stamp T m false i)..(stamp T m false (i+1)),
         h.d r * u r - h.d r * atNode T m u (i+1) := by
  unfold approx sumIncr
  induction k with
  | zero => simp [primitive,stamp_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,← ih]
    unfold atNode
    linear_combination h.local_error hu (stamp T m false k) (stamp T m false (k+1))

end Weight

end UV.MovingChargedDepth.Maximal
