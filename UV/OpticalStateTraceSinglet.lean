import UV.OpticalStateTraceBulk
import UV.OpticalStateTraceMixedDivision

/-! Compare the mixed electric, scalar and quartic coefficients and connected logarithm in the same physical preparation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.MovingChargedDepth
open Product CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

open UV.SectorPlane UV.NeutralTipPair

variable (M : Model) (w : Bool) (l : ℤ) (N : ℕ)
  {d e : Preparation} {ρ : State →L[ℂ] State}
  (rd : Represents d.v ρ) (re : Represents e.v ρ)

include rd re
theorem mixed_prepared_eq (A : M.MixedOrders) (i : Triple.Index) :
    sum (M.mixedOrd w l N d A i) = sum (M.mixedOrd w l N e A i) := by
  simp only [sum,mixedOrd,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  exact (bulk_shared (q.applyWeight w) (fun _ => false) l N rd re).2

theorem mixed_ground_eq (D : M.MixedOrders) (i : Triple.Index) :
    sum (M.mixedGround w l N d D i) = sum (M.mixedGround w l N e D i) := by
  by_cases h : i = 0
  · simp only [mixedGround,h,if_true,sum,List.map_cons,List.map_nil,
      vacuum_eq M.constitutive l N rd re]
  · simp only [mixedGround,if_neg h]
    exact mixed_prepared_eq M w l N rd re D i

theorem mixed_connected_eq (A D : M.MixedOrders) (i : Triple.Index) :
    let f := fun t => M.mixedGround w l N t D
    let g := fun t => Triple.divide (sum (f t 0)) (M.mixedOrd w l N t A) (f t)
    sum (g d i) = sum (g e i) ∧
      sum (Triple.connected (f d) i) = sum (Triple.connected (f e) i) := by
  intro f g
  have p : 0 < (sum (f d 0)).re := (M.singlet_positive w l N d D).2.1
  have h : sum (f d 0) ≠ 0 := fun t => ne_of_gt p (congrArg Complex.re t)
  have u := mixed_ground_eq M w l N rd re D
  exact ⟨mixed_division_eq (mixed_prepared_eq M w l N rd re A) u h i,mixed_log_eq u h i⟩

end UV.OpticalMoment.StateTrace
