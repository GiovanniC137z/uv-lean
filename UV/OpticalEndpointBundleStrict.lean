import UV.OpticalEndpointBundleStrip
import UV.OpticalEndpointBundleFlatNull

/-! The diagonal kernel is strictly positive for every nonzero complex state at every initial flat connection. A null state would pair to zero with a dense family of short-time probes. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

variable (S:Static)
variable (r:Rotor.Cell)

theorem shortField_limit (v : State) (f : Test) :
    Tendsto (fun n=>(M.shorter n).flatPair S r v (injectTest f)) atTop (𝓝 (inner ℂ v (injectTest f))) := by
  obtain ⟨R,i,b⟩:=M.shortField_dom S r v f
  have h:=tendsto_integral_of_dominated_convergence R
    (fun n=>(M.shortField_m S r v f n).aestronglyMeasurable) i b (M.shortField_point S r v f)
  have m : Measurable (fun a=>inner ℂ (v a) (injectTest f a)) :=
    continuous_inner.measurable.comp ((state_m v).prodMk (state_m (injectTest f)))
  have e:=integral_map (M.end_m 0).aemeasurable (μ:=M.geometry) m.aestronglyMeasurable
  rw [M.here] at e
  rw [L2.inner_def,e]
  exact h.congr fun n=>M.shortField_eq S r v f n

theorem shortField_injective {v : State} (h : (M.flatPair S r v v).re=0) : v=0 := by
  have zero (f : Test) : inner ℂ v (injectTest f)=0 := by
    apply tendsto_nhds_unique (M.shortField_limit S r v f)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact (M.flat_prefix_zero S r h m _).symm
  have d : DenseRange injectTest :=
    BoundedContinuousFunction.toLp_denseRange ℂ stationary ℂ (by norm_num)
  have e : (fun w=>inner ℂ v w)=(fun _=>0) :=
    d.equalizer (continuous_const.inner continuous_id) continuous_const (funext zero)
  exact (inner_self_eq_zero (𝕜:=ℂ)).mp (congrFun e v)

theorem magnetic_diagonal {v : State} (h : v≠0) :
    0<(M.flatPair S r v v).re ∧ (M.flatPair S r v v).im=0 :=
  ⟨lt_of_le_of_ne (M.flat_nonneg S r v) (fun e=>h (M.shortField_injective S r e.symm)),
    (M.flat_comparison S r v).2⟩

end Model

end UV.OpticalMoment
