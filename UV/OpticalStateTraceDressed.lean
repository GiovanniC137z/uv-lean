import UV.OpticalStateTraceElectric

/-! A refactorization of the positive normal density can be used at once in every graph and at every electric order. The same photon and carrier data give the same numerator, vacuum series, quotient and connected logarithm. -/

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

open UV.SlabPhoton.Vacuum

variable (M : Model) {d : ℕ} (D : PairSpecies d)
  {p : Preparation} {ρ : State →L[ℂ] State}
  {J : Type} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
  (j : HilbertBasis J ℂ (fibre d))

theorem dressed_same (rp : Represents p.v ρ) {vac tested : ℕ → Coeff}
    (h : ∀ i, M.ElectricOrder D p (M.chargedModes j) (portLaw J) (vac (i+1)))
    (k : ∀ i, M.ElectricOrder D p (M.chargedModes j) (portLaw J) (tested i)) :
    ∃ A V : Preparation → ℕ → Coeff, A p = tested ∧ V p = vac ∧
      (∀ i, SameOrder M D (M.chargedModes j) (portLaw J) (fun u => A u i)) ∧
      (∀ i, SameOrder M D (M.chargedModes j) (portLaw J) (fun u => V u (i+1))) ∧
      ∀ (q : Preparation), Represents q.v ρ → ∀ n,
      let B := M.seaSeries D q (V q)
      let R := M.seaSeries D p vac
      let Q := flight_normalized M D A V
      0 < (Coeff.sum (B 0)).re ∧ Coeff.sum (B 0) ≠ 0 ∧
      Good (B n) ∧ Good (A q n) ∧ Good (Q q n) ∧ Good (logarithm B n) ∧
      Coeff.sum (A q n) = Coeff.sum (tested n) ∧ Coeff.sum (B n) = Coeff.sum (R n) ∧
      Coeff.sum (Q q n) = Coeff.sum (Q p n) ∧
      Coeff.sum (logarithm B n) = Coeff.sum (logarithm R n) := by
  choose a ha ea using fun i => recover M D (k i)
  choose b hb eb using fun i => recover M D (h i)
  let A := fun u i => a i u
  let V := fun u i => Nat.casesOn (motive := fun _ => Coeff) i (vac 0) (fun r => b r u)
  have v : V p = vac := by
    funext i
    cases i with
    | zero => rfl
    | succ r => exact eb r
  have a₀ : A p = tested := funext ea
  have bg (i) : SameOrder M D (M.chargedModes j) (portLaw J) (fun u => V u (i+1)) := hb i
  have ag (i) : SameOrder M D (M.chargedModes j) (portLaw J) (fun u => A u i) := ha i
  refine ⟨A,V,a₀,v,ag,bg,?_⟩
  intro q rq n B R Q
  have e := M.spacetime_frame (spinCount d) j (M.filmBasis d)
  obtain ⟨c,_,z,g,f,y,l,_⟩ := M.carrier_flight_dressed_uv D q j
    (vac := V q) (tested := A q) (fun i => evaluated M D (bg i) q)
    (fun i => evaluated M D (ag i) q) n
  obtain ⟨x,r⟩ := sea_connected_eq M D rq rp e A V ag bg n
  refine ⟨c,z,g,f,y,l,?_,?_,x,?_⟩
  · rw [←a₀]
    exact electric_eq M D rq rp e (ag n)
  · unfold R
    rw [←v]
    exact sea_series_eq M D rq rp e V bg n
  · unfold R
    rw [←v]
    exact r

end UV.OpticalMoment.StateTrace
