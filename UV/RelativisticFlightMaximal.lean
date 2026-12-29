import UV.RelativisticFlightGraph
import UV.RelativisticFlightAllLp

/-! The deterministic maximal primitive is the supremum over all subintervals of the measured slab. In particular it controls every truncated primitive used in the moving-phase estimate. -/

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

variable (P:M.Path) (z:Photon)
def intervalSizes:Set ℝ:={x | ∃ s u:ℝ,0≤s ∧ s≤u ∧ u≤M.T ∧
    x=‖∫ t in Ioc s u,M.sampleAt P z t‖}
def timeHeight:=sSup (M.intervalSizes P z)

theorem sizes_bounded:BddAbove (M.intervalSizes P z):=by
  refine ⟨M.T,?_⟩
  rintro x ⟨s,u,a,b,c,rfl⟩
  rw [←intervalIntegral.integral_of_le b]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) (fun t _=>
    M.flightSample_unit P z t)).trans ?_
  rw [one_mul,abs_of_nonneg (sub_nonneg.mpr b)]
  linarith
theorem height_control {s u:ℝ} (hs:0≤s) (hu:u≤M.T):
    ‖∫ t in Ioc s u,M.sampleAt P z t‖≤M.timeHeight P z:=by
  apply le_csSup (M.sizes_bounded P z)
  rcases le_total s u with a|a
  · exact ⟨s,u,hs,a,hu,rfl⟩
  exact ⟨0,0,le_rfl,le_rfl,M.ht.le,by simp [Ioc_eq_empty_of_le a]⟩
theorem height_nn:0≤M.timeHeight P z:=
  (norm_nonneg _).trans (M.height_control P z (s:=0) le_rfl (u:=M.T) le_rfl)
theorem gate_height {s u:ℝ} (hu:u≤M.T) {r:ℝ} (hr:r∈Icc 0 M.T):
    ‖Flight.primitive M.T (M.gateAt P s u z) r‖≤M.timeHeight P z:=by
  rw [Flight.primitive,gateAt,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,Ioc_inter_Ioc,min_eq_left hu]
  exact M.height_control P z (le_max_of_le_right hr.1) hu

theorem sharp_temporal {h:ℝ≥0∞} (hh:h≠⊤):
    ∃ C:ℝ,0<C ∧ ∀ (Q:M.Path) (y:Photon) (s u:ℝ),u≤M.T→
      eLpNorm (Flight.temporal M.T (M.momentum y.1) (M.gateAt Q s u y)) h (Flight.law M.m M.T)≤
        ENNReal.ofReal (C*L (M.momentum y.1)*M.timeHeight Q y):=by
  obtain ⟨n,a,b⟩:=finite_even hh
  have k:=timePrice_nn n M.T
  refine ⟨1+timePrice n M.T,by positivity,?_⟩
  intro Q y s u hu
  have g:Measurable (M.gateAt Q s u y):=
    M.gateAt_m (p:=fun _=>Q) (z:=fun _=>y) (s:=fun _=>s) (u:=fun _=>u)
      measurable_const measurable_id measurable_const measurable_const measurable_const
  have gi:Integrable (M.gateAt Q s u y) M.slab:=
    Integrable.of_bound g.aestronglyMeasurable 1 (.of_forall (M.gateAt_unit Q s u y))
  have j:Measurable (Flight.temporal M.T (M.momentum y.1) (M.gateAt Q s u y)):=
    (StronglyMeasurable.integral_prod_right' (ν:=M.slab)
      (f:=fun x:Flight.Track × ℝ=>M.gateAt Q s u y x.2*Z (M.momentum y.1) x.2 x.1)
      ((g.comp measurable_snd).mul (cis_ct.measurable.comp (dot_m
        (Flight.path_m measurable_fst measurable_snd) measurable_const))).stronglyMeasurable).measurable
  have t:=temporal_even M.hm M.ht (M.momentum y.1) g gi (fun _ r=>M.gate_height Q y hu r) a
  rw [mul_assoc,mul_comm (L _)]
  exact lp_from_even j (by omega) b k (mul_nonneg (M.height_nn ..) (L_pos _).le) t

end Model

end UV.OpticalMoment
