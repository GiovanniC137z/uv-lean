import UV.OpticalStateTraceStability

/-! Positive approximating states may use unrelated decompositions. Only convergence of the nuclear budget is required. -/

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

variable {I : Type} {f : Filter I} {s : I → Preparation} {d : Preparation}

def Approaches (f : Filter I) (s : I → Preparation) (d : Preparation) : Prop :=
  ∃ (ρ : State →L[ℂ] State) (σ : I → State →L[ℂ] State) (c : I → ℝ),
    ρ.IsPositive ∧ Represents d.v ρ ∧ Tendsto c f (𝓝 0) ∧
    ∀ i, (σ i).IsPositive ∧ Represents (s i).v (σ i) ∧ c i ∈ costs (ρ - σ i)

theorem Approaches.value (a : Approaches f s d) {Y : Preparation → ℂ}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ρ σ : State →L[ℂ] State} {d e : Preparation}
        {J : Type} {C : ℝ}, ρ.IsPositive → σ.IsPositive →
        Represents d.v ρ → Represents e.v σ → NuclearCost J (ρ - σ) C →
        ‖Y d - Y e‖ ≤ K*C) :
    Tendsto (fun i => Y (s i)) f (𝓝 (Y d)) := by
  obtain ⟨ρ,σ,c,hp,rd,t,hc⟩ := a
  obtain ⟨K,_,b⟩ := h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have u : Tendsto (fun i => K*c i) f (𝓝 0) := by simpa using t.const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun _ => norm_nonneg _) (fun i => ?_)
  obtain ⟨hq,r,J,c'⟩ := hc i
  rw [norm_sub_rev]
  exact b hp hq rd r c'

variable (M : Model) (l : ℤ) (N : ℕ)
theorem term_limit (a : Approaches f s d) (q : M.Shifting) :
    Tendsto (fun i => (q.term l N (s i)).value) f (𝓝 (q.term l N d).value) := by
  obtain ⟨K,k,h⟩ := graph_stability M l N q
  refine a.value (Y := fun x => (q.term l N x).value) ⟨K,k,?_⟩
  intro ρ σ d e J C hp hq rd re c
  exact (h hp hq rd re c).2

theorem prepared_limit (a : Approaches f s d) (A : M.GraphOrders) (n : ℕ) :
    Tendsto (fun i => sum (M.preparedGraphs l N (s i) A n)) f
      (𝓝 (sum (M.preparedGraphs l N d A n))) := by
  simp only [sum,preparedGraphs]
  induction A n with
  | nil => exact tendsto_const_nhds
  | cons q L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (term_limit M l N a q).add ih

theorem vacuum_limit (a : Approaches f s d) (D : M.GraphOrders) (n : ℕ) :
    Tendsto (fun i => sum (M.vacuumGraphs l N (s i) D n)) f
      (𝓝 (sum (M.vacuumGraphs l N d D n))) := by
  cases n with
  | succ n => exact prepared_limit M l N a D _
  | zero =>
    simp only [vacuumGraphs,sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact a.value (Y := fun x => (M.angularVacuum l N x).value) (vacuum_stability M l N)

end UV.OpticalMoment.StateTrace
