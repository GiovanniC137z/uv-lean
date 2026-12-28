import UV.OpticalEndpointShiftComparison

/-! Injectivity on the line bundle. The phase of the lifted coordinate tends to one on the same sequence of shrinking cylinders as the lattice product. -/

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


variable (j:ℝ) (l:ℤ) (N:ℕ)

theorem wind_prefix_zero {v : State} (h : (M.twistedPairing j l N v v).re=0) (n : ℕ) (w : State) :
    (M.shorter (n+1)).twistedPairing j l N v w=0 := by
  induction n generalizing w with
  | zero => exact M.wind_halve j l N h w
  | succ n ih => exact (M.shorter (n+1)).wind_halve j l N (by rw [ih v];rfl) w

theorem wind_limit (v : State) (f : Test) :
    Tendsto (fun n=>(M.shorter n).twistedPairing j l N v (injectTest f)) atTop
      (𝓝 (inner ℂ v (injectTest f))) := by
  obtain ⟨R,i,b⟩:=M.short_dominated l N v f
  let F:=fun n q=>(M.shorter n).twistedForm j l N v (injectTest f) (M.prefixAt q n)
  have m (n:ℕ):Measurable (F n) :=
    ((M.shorter n).twisted_meas j l N v _).comp (M.prefix_m n)
  have g (n:ℕ) : ∀ᵐ q ∂M.geometry,‖F n q‖≤R q := by
    filter_upwards [b n] with q h
    unfold F
    rw [(M.shorter n).twisted_norm]
    exact h
  have lmt : ∀ᵐ q ∂M.geometry, Tendsto (fun n=>F n q) atTop
      (𝓝 (inner ℂ (v (M.endAt 0 q)) (injectTest f (M.endAt 0 q)))) := by
    filter_upwards [M.short_pointwise l N v f] with q h
    have a:=(M.prefix_wind j q).mul h
    rw [one_mul] at a
    exact a
  have h:=tendsto_integral_of_dominated_convergence R
    (fun n=>(m n).aestronglyMeasurable) i g lmt
  have d : Measurable (fun a=>inner ℂ (v a) (injectTest f a)) :=
    continuous_inner.measurable.comp ((state_m v).prodMk (state_m (injectTest f)))
  have e:=integral_map (M.end_m 0).aemeasurable (μ:=M.geometry) d.aestronglyMeasurable
  rw [M.here] at e
  rw [L2.inner_def,e]
  apply h.congr
  intro n
  rw [twistedPairing,←M.prefix_law n,integral_map (M.prefix_m n).aemeasurable
    ((M.shorter n).twisted_meas ..).aestronglyMeasurable]

theorem wind_injective {v : State} (h : (M.twistedPairing j l N v v).re=0) : v=0 := by
  have zero (f : Test) : inner ℂ v (injectTest f)=0 := by
    apply tendsto_nhds_unique (M.wind_limit j l N v f)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact (M.wind_prefix_zero j l N h m _).symm
  have d : DenseRange injectTest :=
    BoundedContinuousFunction.toLp_denseRange ℂ stationary ℂ (by norm_num)
  have e : (fun w=>inner ℂ v w)=(fun _=>0) :=
    d.equalizer (continuous_const.inner continuous_id) continuous_const (funext zero)
  exact (inner_self_eq_zero (𝕜:=ℂ)).mp (congrFun e v)

theorem wind_strict {v : State} (h : v≠0) :
    0<(M.twistedPairing j l N v v).re ∧ (M.twistedPairing j l N v v).im=0 :=
  ⟨lt_of_le_of_ne (M.wind_nn j l N v) (fun e=>h (M.wind_injective j l N e.symm)),
    (M.wind_comparison j l N v).2.2⟩

end Model

end UV.OpticalMoment
