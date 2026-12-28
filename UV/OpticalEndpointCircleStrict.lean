import UV.OpticalEndpointCircleInitial

/-! A zero of the diagonal would propagate to arbitrarily short times. Testing against a dense class at time zero proves strict positivity for every nonzero state. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

variable (l : ℤ) (N : ℕ)

theorem short_limit (v : State) (f : Test) :
    Tendsto (fun n=>(M.shorter n).pairing l N v (injectTest f)) atTop (𝓝 (inner ℂ v (injectTest f))) := by
  obtain ⟨R,i,b⟩:=M.short_dominated l N v f
  have h:=tendsto_integral_of_dominated_convergence R
    (fun n=>(M.short_m l N v f n).aestronglyMeasurable) i b (M.short_pointwise l N v f)
  have m : Measurable (fun a=>inner ℂ (v a) (injectTest f a)) :=
    continuous_inner.measurable.comp ((state_m v).prodMk (state_m (injectTest f)))
  have e:=integral_map (M.end_m 0).aemeasurable (μ:=M.geometry) m.aestronglyMeasurable
  rw [M.here] at e
  rw [L2.inner_def,e]
  exact h.congr fun n=>M.short_eq l N v f n

theorem short_injective {v : State} (h : (M.pairing l N v v).re=0) : v=0 := by
  have zero (f : Test) : inner ℂ v (injectTest f)=0 := by
    apply tendsto_nhds_unique (M.short_limit l N v f)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact (M.prefix_null l N h m _).symm
  have d : DenseRange injectTest :=
    BoundedContinuousFunction.toLp_denseRange ℂ stationary ℂ (by norm_num)
  have e : (fun w=>inner ℂ v w)=(fun _=>0) :=
    d.equalizer (continuous_const.inner continuous_id) continuous_const (funext zero)
  exact (inner_self_eq_zero (𝕜:=ℂ)).mp (congrFun e v)

theorem strict_diagonal {v : State} (h : v≠0) :
    0<(M.pairing l N v v).re ∧ (M.pairing l N v v).im=0 :=
  ⟨lt_of_le_of_ne (M.diagonal_nn l N v) (fun e=>h (M.short_injective l N e.symm)),
    (M.vacuum_comparison l N v).2.2⟩

end Model

end UV.OpticalMoment
