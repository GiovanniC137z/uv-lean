import UV.OpticalStateTraceAssemble
import UV.OpticalStateTraceCost

/-! Retain an arbitrary finite set of preparation columns and one fixed nonzero column. The nuclear budget of the omitted part is exactly the omitted sum of squared norms. -/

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

variable (d : Preparation) (s : Finset ℕ)

def kept := insert d.nz.choose s
def retain (i : ℕ) := if i ∈ kept d s then d.v i else 0
def omitColumn (i : ℕ) := if i ∈ kept d s then (0 : State) else d.v i

def partialState : Preparation where
  v := retain d s
  trace := d.trace.of_nonneg_of_le (fun _ => sq_nonneg _) fun i => by
    unfold retain
    split
    · exact le_rfl
    simp
  nz := ⟨d.nz.choose,by simpa [retain,kept] using d.nz.choose_spec⟩

theorem finite_columns (i : ℕ) (a : i ∉ kept d s) :
    (partialState d s).v i = 0 := by simp [partialState,retain,a]

def lost := (∑' i, ‖d.v i‖^2) - ∑ i ∈ kept d s, ‖d.v i‖^2

theorem lost_sum : HasSum (fun i => ‖omitColumn d s i‖^2) (lost d s) := by
  have t : (∑' i, ‖(partialState d s).v i‖^2) = ∑ i ∈ kept d s, ‖d.v i‖^2 := by
    rw [tsum_eq_sum (s := kept d s) (fun i b => by rw [finite_columns d s i b]; simp)]
    exact Finset.sum_congr rfl fun i hi => by simp [partialState,retain,hi]
  unfold lost
  rw [←t]
  refine (d.trace.hasSum.sub (partialState d s).trace.hasSum).congr_fun fun i => ?_
  by_cases hi : i ∈ kept d s <;> simp [omitColumn,partialState,retain,hi]

theorem residual_sum : HasSum (fun i => rank (omitColumn d s i))
    (state d - state (partialState d s)) := by
  refine ((state_sum d).sub (state_sum (partialState d s))).congr_fun fun i => ?_
  ext x
  by_cases hi : i ∈ kept d s <;> simp [omitColumn,partialState,retain,rank,hi]

theorem lost_cost : NuclearCost ℕ (state d - state (partialState d s)) (lost d s) := by
  have h := lost_sum d s
  refine ⟨omitColumn d s,omitColumn d s,?_,?_,?_⟩
  · simpa only [pow_two] using h.summable
  · simpa only [pow_two] using h.tsum_eq.le
  exact residual_sum d s

end UV.OpticalMoment.StateTrace
