import UV.OpticalStateTraceSeaVacuum

/-! A single electric-order expression evaluated on different preparations. The photon data, graph insertions, packet labels, ordering and complex scaling are shared. -/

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

inductive SameOrder (w : Waves X (M.film d)) (μ : Measure X) [SFinite μ] :
    (Preparation → Coeff) → Prop
  | graph {n : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {P H}
      (f : M.DressedFlight D w μ n P ν H) (x y : Fin n → Packet) (l r : List (Fin n))
      (i : exactList (P.left ++ l)) (j : exactList (P.right ++ r)) :
      SameOrder w μ (fun t =>
        [M.flightNumerator (M.seaWeight D n) t ν (M.testedValue x y l r H)])
  | zero : SameOrder w μ (fun _ => [])
  | add {u v} (a : SameOrder w μ u) (b : SameOrder w μ v) :
      SameOrder w μ (fun t => u t ++ v t)
  | scale (c : ℂ) {u} (a : SameOrder w μ u) :
      SameOrder w μ (fun t => Coeff.scale c (u t))

theorem evaluated {F} (h : SameOrder M D w μ F) (t : Preparation) :
    M.ElectricOrder D t w μ (F t) := by
  induction h with
  | graph f x y l r i j => exact .graph f x y l r i j
  | zero => exact .zero
  | add _ _ a b => exact .add a b
  | scale c _ a => exact .scale c a

theorem recover {u} (h : M.ElectricOrder D p w μ u) :
    ∃ F, SameOrder M D w μ F ∧ F p = u := by
  induction h with
  | graph f x y l r i j => exact ⟨_,.graph f x y l r i j,rfl⟩
  | zero => exact ⟨_,.zero,rfl⟩
  | add _ _ a b =>
    obtain ⟨_,f,rfl⟩ := a
    obtain ⟨_,g,rfl⟩ := b
    exact ⟨_,.add f g,rfl⟩
  | scale c _ a =>
    obtain ⟨_,f,rfl⟩ := a
    exact ⟨_,.scale c f,rfl⟩

end UV.OpticalMoment.StateTrace
