import UV.RelativisticFlightSeaPrice

/-! With a first heat insertion a measured outgoing time is an actual row, not point evaluation on an L² equivalence class. The row keeps its spatial packet and all its photon labels. -/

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

def singleProbe (a:FlightProbe):M.Ticket n:=.fixed a.size a.nn

def exitPacket (A:M.Ribbon n d) (a:FlightProbe) (s:M.Trial n→SpinTime d)
    (y:M.Trial n→Site) (p:M.Shot n):M.film d:=
  a.amp (p.2+y p.1) • A.out p (s p.1)

theorem exit_paid (A:M.Ribbon n d) (a:FlightProbe) {s:M.Trial n→SpinTime d}
    {y:M.Trial n→Site} (r:Measurable s) (e:Measurable y):
    M.SceneTip d ((M.singleProbe a).join A.rowFee) (M.exitPacket A a s y):=by
  refine ⟨(((measurable_of_countable a.amp).comp
    (measurable_snd.add (e.comp measurable_fst))).stronglyMeasurable.smul
      (A.out_m measurable_id (r.comp measurable_fst))),fun u h=>?_⟩
  rw [M.invoice_join]
  refine le_trans ?_ ((A.row_summed u h (s u)).times (M.invoice (M.singleProbe a) u h))
  apply ENNReal.tsum_le_tsum
  intro k
  apply ENNReal.pow_le_pow_left
  have b:summed (fun j=>‖a.amp j‖ₑ) (ENNReal.ofReal a.size):=a.square
  change ‖M.exitPacket A a s y (u,k)‖ₑ≤M.invoice (M.singleProbe a) u h*‖A.out (u,k) (s u)‖ₑ
  rw [exitPacket,←ofReal_norm_eq_enorm,norm_smul,ENNReal.ofReal_mul (norm_nonneg _),
    ofReal_norm_eq_enorm,ofReal_norm_eq_enorm,invoice,singleProbe,M.amount_fixed]
  exact mul_le_mul' (b.point _) le_rfl

theorem sample_strong {Z:Type} [MeasurableSpace Z] (f:Z→AllStrength.Sample (SpinTime d))
    (a:Measurable (fun p:Z × SpinTime d=>(f p.1).val p.2)):
    StronglyMeasurable (fun z=>(f z).vec (M.filmLaw d)):=by
  apply from_coordinates (M.filmBasis d)
  intro i
  have e (z:Z):inner ℂ (M.filmBasis d i) ((f z).vec (M.filmLaw d))=
      ∫ x,(f z).val x*conj (M.filmBasis d i x) ∂M.filmLaw d:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(f z).rep (M.filmLaw d)] with x hx
    rw [RCLike.inner_apply,hx]
  simp_rw [e]
  exact (a.mul (Complex.continuous_conj.measurable.comp
    ((Lp.stronglyMeasurable _).measurable.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

end Model

end UV.OpticalMoment
