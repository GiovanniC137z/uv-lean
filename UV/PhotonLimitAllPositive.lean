import UV.PhotonLimitSequencePositive
import UV.PhotonLimitCountableSupport

/-! Full L² reflection inequality for cylinder-measurable observables of all test readings. The function of the history can be nonlinear and unbounded. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]
variable [Module ℝ F] [TopologicalSpace F]
variable {D:Law}
open Submodule

open UV.OpticalMoment Magnetic
namespace State
variable (X Y:State D F)


def history (ω:D.Ω):F→ℝ:=fun f=>X.z ω f
theorem history_m:Measurable X.history:=measurable_pi_lambda _ X.measurable
def PositiveHistories:Prop:=
  ∀ g:(F→ℝ)→ℂ, Measurable g→MemLp (g ∘ X.history) 2 D.μ→MemLp (g ∘ Y.history) 2 D.μ→
    positive (∫ ω,g (X.history ω)*conj (g (Y.history ω)) ∂D.μ)

variable {X Y}
theorem PositivePair.all (h:X.PositivePair Y):X.PositiveHistories Y:=by
  intro g m u w
  obtain ⟨t,a,v,p,e⟩:=Cylinder.factor m
  haveI:Countable ↥t:=a.to_subtype
  have r (P:State D F) (ω:D.Ω):g (P.history ω)=v (observeSeries (fun i:↥t=>i.val) P ω):=e _
  have s (P:State D F):g ∘ P.history=v ∘ observeSeries (fun i:↥t=>i.val) P:=funext (r P)
  rw [s] at u w
  simp only [r]
  exact h.countable _ p u w

end State

end Testing
end UV.PhotonLimit
