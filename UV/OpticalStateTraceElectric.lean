import UV.OpticalStateTraceFlight
import UV.OpticalStateTraceDiagram

/-! Evaluate one expression on two decompositions. The joint flight bound supplies integrability before comparing their sums. -/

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

open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.Flight
open Hopping Hopping.Window Gap Magnetic AllStrength SlabKernel
open UV.FixedShell

variable (M : Model) {d : ℕ} (D : PairSpecies d)
  {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {w : Waves X (M.film d)} {p q : Preparation} {ρ : State →L[ℂ] State}
  (rp : Represents p.v ρ) (rq : Represents q.v ρ) (t : w.tight μ)

include rp rq t
theorem electric_eq {F} (h : SameOrder M D w μ F) :
    Coeff.sum (F p) = Coeff.sum (F q) := by
  induction h with
  | @graph n Y _ ν _ P H f x y l r i j =>
    have a := M.flight_joint x y l r (M.dressed_flight D t f) i j
    have c := flight_shared M (M.seaWeight D n) (M.flightPacket_paid P) a rp rq
    simp only [Coeff.sum,List.map_cons,List.map_nil,c.2]
  | zero => rfl
  | add _ _ a b => rw [Coeff.sum_append,Coeff.sum_append,a,b]
  | scale _ _ a => rw [Coeff.sum_scale,Coeff.sum_scale,a]

theorem sea_series_eq (F : Preparation → ℕ → Coeff)
    (h : ∀ i, SameOrder M D w μ (fun u => F u (i+1))) (n : ℕ) :
    Coeff.sum (M.seaSeries D p (F p) n) = Coeff.sum (M.seaSeries D q (F q) n) := by
  cases n with
  | zero =>
    simp only [seaSeries,Coeff.sum,List.map_cons,List.map_nil,(sea_shared M D rp rq).2]
  | succ n => exact electric_eq M D rp rq t (h n)

def flight_normalized (A V : Preparation → ℕ → Coeff) (u : Preparation) :=
  let z := M.seaSeries D u (V u)
  quotient (Coeff.sum (z 0)) (A u) z

theorem sea_connected_eq (A V : Preparation → ℕ → Coeff)
    (a : ∀ i, SameOrder M D w μ (fun u => A u i))
    (b : ∀ i, SameOrder M D w μ (fun u => V u (i+1))) (n : ℕ) :
    Coeff.sum (flight_normalized M D A V p n) = Coeff.sum (flight_normalized M D A V q n) ∧
    Coeff.sum (logarithm (M.seaSeries D p (V p)) n) =
      Coeff.sum (logarithm (M.seaSeries D q (V q)) n) := by
  have s := sea_series_eq M D rp rq t V b
  exact ⟨division_eq (A := A p) (A' := A q) (fun i => electric_eq M D rp rq t (a i)) s n,
    log_eq s n⟩

end UV.OpticalMoment.StateTrace
