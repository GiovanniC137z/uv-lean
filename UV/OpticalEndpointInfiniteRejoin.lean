import UV.OpticalEndpointInfiniteEndpoints

/-! Spatial loop chart with all real photon frequencies independent. Unit-segment interpolation parameters and any other finite auxiliary variables are integrated outside the common history. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open Product Model UV.CommonSink CircleClock RadialCut
namespace Plan

variable {n m : ℕ} {G : CTPacketGraph (Fin n) m} (P : Plan G) (M : Model)
    {A Y : Type} [MeasurableSpace A] [MeasurableSpace Y] (a : Fin n→Bool)

def route (A : Type) [MeasurableSpace A] : Fiber (Aug (P.Z × A)) n where
  M := M
  k x := P.k x.2.1
  k_m i := (P.k_m i).comp measurable_snd.fst
  openAt e i := if e then G.openEnd (G.dst i) else G.openEnd (G.src i)
  kind := a

def profile (z : P.Z) := ∏ i,line G (M.slice n) i (P.k z i)
theorem spatial_weight (x : Aug (P.Z × A)) :
    (P.route M a A).weight x=P.profile M x.2.1 := by
  simp only [Fiber.weight,route,Bool.false_eq_true,if_false,if_true,profile,line]

theorem profile_nonneg (z : P.Z) : 0≤P.profile M z :=
  Finset.prod_nonneg fun i _=>line_nn _ _ i _

theorem profile_meas : Measurable (P.profile M) :=
  Finset.measurable_prod _ fun i _=>(line_m G _ i).comp (P.k_m i)

def sample (z : P.Z) := P.packet z*(P.profile M z:ℂ)

theorem sample_m : Measurable (P.sample M) :=
  P.packet_m.mul (Complex.measurable_ofReal.comp (P.profile_meas M))

theorem sample_norm (z : P.Z) : ‖P.sample M z‖=‖P.packet z‖*P.profile M z := by
  rw [sample,norm_mul,Complex.norm_real,Real.norm_of_nonneg (P.profile_nonneg M z)]

theorem sample_int : Integrable (P.sample M) P.μ := by
  refine (P.pay _ (M.slice_pos n)).mono' (P.sample_m M).aestronglyMeasurable ?_
  exact ae_of_all _ fun z=>(P.sample_norm M z).le

abbrev Data (A Y : Type) := P.Z × A × Modes ℝ n × Y
abbrev law (ρ : Measure A) (ν : Measure Y) := P.μ.prod (ρ.prod (Fiber.frequencies n ν))

def pull (q : M.History × P.Data A Y) : (P.route M a A).Base × Y :=
  ((q.1.1,(q.1.2,q.2.1,q.2.2.1),q.2.2.2.1),q.2.2.2.2)

theorem pull_m : Measurable (P.pull M a (A:=A) (Y:=Y)) :=
  (measurable_fst.fst.prodMk ((measurable_fst.snd.prodMk
    (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk
    measurable_snd.snd.snd.fst)).prodMk measurable_snd.snd.snd.snd

def graph (F : (P.route M a A).Base × Y→ℂ) (q : M.History × P.Data A Y) :=
  P.sample M q.2.1 * F (P.pull M a q)

theorem graph_m {F : (P.route M a A).Base × Y→ℂ} (f : Measurable F) :
    Measurable (P.graph M a F) :=
  ((P.sample_m M).comp measurable_snd.fst).mul (f.comp (P.pull_m M a))

end Plan

end ContinuousLoop

end UV.OpticalMoment
