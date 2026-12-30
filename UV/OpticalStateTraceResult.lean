import UV.OpticalStateTraceValues
import UV.OpticalStateTraceRoot

/-! Every nonzero positive nuclear density on the full optical state space defines the same bare coefficients for any two column decompositions. The theorem also permits different unitary presentations of the physical quotient. -/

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

variable {J : Type} {C : ℝ} {ρ : State →L[ℂ] State}

theorem weight_eq {d e : Preparation} (rd : Represents d.v ρ) (re : Represents e.v ρ) :
    (∑' i, ‖d.v i‖^2) = ∑' i, ‖e.v i‖^2 := by
  simpa using same_mass (1 : State →L[ℂ] State) d.trace e.trace rd re

theorem all_states (h : NuclearCost J ρ C) (hp : ρ.IsPositive) (hn : ρ ≠ 0) :
    ∃ d : Preparation, Represents d.v ρ ∧ ∀ e : Preparation, Represents e.v ρ →
      (∑' i, ‖e.v i‖^2) ≤ C ∧ ∀ (M : Model) (l : ℤ) (N : ℕ) (A D : M.GraphOrders) (n : ℕ),
      sum (M.preparedGraphs l N d A n) = sum (M.preparedGraphs l N e A n) ∧
      sum (M.vacuumGraphs l N d D n) = sum (M.vacuumGraphs l N e D n) ∧
      sum (normalized M l N A D d n) = sum (normalized M l N A D e n) ∧
      sum (logarithm (M.vacuumGraphs l N d D) n) =
        sum (logarithm (M.vacuumGraphs l N e D) n) := by
  obtain ⟨d,rd,hd⟩ := preparation h hp hn
  exact ⟨d,rd,fun _ re => ⟨(weight_eq re rd).trans_le hd,fun M l N A D n =>
    ⟨prepared_eq M l N rd re A n,denominator_eq M l N rd re D n,connected_eq M l N rd re A D n⟩⟩⟩

variable {L R : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]

theorem quotient_density (h : NuclearCost J ρ C) (hp : ρ.IsPositive) (hn : ρ ≠ 0)
    (M : Model) (w : Bool) (l : ℤ) (N : ℕ) (vac tested : M.OrbitOrders L) :
    ∃ d : Preparation, Represents d.v ρ ∧ ∀ (U : L ≃ₗᵢ[ℂ] R) (n : ℕ),
      let D := fun e (V : L ≃ₗᵢ[ℂ] R) => M.constitutive.vacuumGraphs l N e (M.withWeight w (M.descend V vac))
      let A := fun e (V : L ≃ₗᵢ[ℂ] R) => M.constitutive.preparedGraphs l N e (M.withWeight w (M.descend V tested))
      let Q := fun e (V : L ≃ₗᵢ[ℂ] R) => quotient (sum (D e V 0)) (A e V) (D e V)
      0 < (sum (D d U 0)).re ∧ (sum (D d U 0)).im = 0 ∧
      Good (D d U n) ∧ Good (A d U n) ∧ Good (Q d U n) ∧ Good (logarithm (D d U) n) ∧
      ∀ (e : Preparation) (_ : Represents e.v ρ) (V : L ≃ₗᵢ[ℂ] R),
        sum (A d U n) = sum (A e V n) ∧ sum (D d U n) = sum (D e V n) ∧
        sum (Q d U n) = sum (Q e V n) ∧
        sum (logarithm (D d U) n) = sum (logarithm (D e V) n) := by
  obtain ⟨d,rd,H⟩ := all_states h hp hn
  refine ⟨d,rd,fun U n => ?_⟩
  obtain ⟨hr,hi,hd,ha,hq,hl,_⟩ := M.omega_quotient U w l N d vac tested n
  refine ⟨hr,hi,hd,ha,hq,hl,fun e re V => ?_⟩
  have hg := (H e re).2 M.constitutive l N (M.withWeight w (M.descend U tested))
    (M.withWeight w (M.descend U vac)) n
  simp only [normalized,quotient_lists] at hg ⊢
  exact hg

end UV.OpticalMoment.StateTrace
