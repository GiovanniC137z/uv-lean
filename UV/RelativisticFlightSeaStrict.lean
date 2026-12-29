import UV.RelativisticFlightSeaShort
import UV.RelativisticFlightSeaLimit

/-! Zero diagonal would force all shorter prefixes to pair to zero against a dense class, contradicting the nonzero preparation. This gives the strict positive real denominator at every finite real hopping strength. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
variable (D:PairSpecies d)

theorem sea_nonneg (v:State) : 0≤(M.seaPair D v v).re :=
  (M.reflected_positive (M.half.seaAmp_m D v) (M.sea_lower_int D v)).1.trans
    (M.sea_comparison D v).1

theorem sea_halve {v:State} (h:(M.seaPair D v v).re=0) (u:State) :
    M.half.seaPair D v u=0 := by
  have m:=M.half.seaAmp_m D v
  have i:=M.sea_lower_int D v
  have a := (M.reflected_positive m i).1
  have b := M.null_center m i (le_antisymm ((M.sea_comparison D v).1.trans_eq h) a)
  exact M.half.null_pairing m b (state_m u) (M.half.sea_integrable D v u)

theorem sea_prefix_zero {v:State} (h:(M.seaPair D v v).re=0) (n:ℕ) (u:State) :
    (M.shorter (n+1)).seaPair D v u=0 := by
  induction n generalizing u with
  | zero => exact M.sea_halve D h u
  | succ n ih =>
    exact (M.shorter (n+1)).sea_halve D (by rw [ih v];rfl) u

theorem shortFlight_limit (v : State) (f : Test) :
    Tendsto (fun n=>(M.shorter n).seaPair D v (injectTest f)) atTop (𝓝 (inner ℂ v (injectTest f))) := by
  obtain ⟨R,i,b⟩:=M.shortFlight_dom D v f
  have h:=tendsto_integral_of_dominated_convergence R
    (fun n=>(M.shortFlight_m D v f n).aestronglyMeasurable) i b (M.shortFlight_point D v f)
  have m : Measurable (fun a=>inner ℂ (v a) (injectTest f a)) :=
    continuous_inner.measurable.comp ((state_m v).prodMk (state_m (injectTest f)))
  have e:=integral_map (M.end_m 0).aemeasurable (μ:=M.geometry) m.aestronglyMeasurable
  rw [M.here] at e
  rw [L2.inner_def,e]
  exact h.congr fun n=>M.shortFlight_eq D v f n

theorem shortFlight_injective {v : State} (h : (M.seaPair D v v).re=0) : v=0 := by
  have zero (f : Test) : inner ℂ v (injectTest f)=0 := by
    apply tendsto_nhds_unique (M.shortFlight_limit D v f)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact (M.sea_prefix_zero D h m _).symm
  have d : DenseRange injectTest :=
    BoundedContinuousFunction.toLp_denseRange ℂ stationary ℂ (by norm_num)
  have e : (fun w=>inner ℂ v w)=(fun _=>0) :=
    d.equalizer (continuous_const.inner continuous_id) continuous_const (funext zero)
  exact (inner_self_eq_zero (𝕜:=ℂ)).mp (congrFun e v)

theorem dispersive_diagonal {v : State} (h : v≠0) :
    0<(M.seaPair D v v).re ∧ (M.seaPair D v v).im=0 :=
  ⟨lt_of_le_of_ne (M.sea_nonneg D v) (fun e=>h (M.shortFlight_injective D e.symm)),
    (M.sea_comparison D v).2⟩

end Model

end UV.OpticalMoment
