import UV.RelativisticFlightLedger

/-! Conditional pieces may retain arbitrary independent carrier variables. Products fix the common geometry and all shared photons. -/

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
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {P Q:M.Ticket n} {F:M.Trial n→X→ℂ} {G:M.Trial n→Y→ℂ}

structure FlightPiece {Y:Type} [MeasurableSpace Y] (P:M.Ticket n)
    (ρ:Measure Y) (F:M.Trial n→Y→ℂ) : Prop where
  m:Measurable (Function.uncurry F)
  abs:∀ u h,(∫⁻ y,‖F u y‖ₑ ∂ρ)≤M.invoice P u h


omit [SFinite μ] in
theorem combine_flight_piece (a:M.FlightPiece P μ F) (c:M.FlightPiece Q ν G) :
    M.FlightPiece (P.join Q) (μ.prod ν) (fun u z=> F u z.1*G u z.2) := by
  refine ⟨(a.m.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (c.m.comp (measurable_fst.prodMk measurable_snd.snd)),fun u h=>?_⟩
  simp_rw [enorm_mul]
  rw [invoice_join]
  refine le_trans ?_ (mul_le_mul' (a.abs u h) (c.abs u h))
  exact le_of_eq (lintegral_prod_mul (a.m.comp (measurable_prodMk_left (x:=u))).enorm.aemeasurable
    (c.m.comp (measurable_prodMk_left (x:=u))).enorm.aemeasurable)

omit [SFinite μ] in
theorem scalar_flight_piece (a:M.FlightPiece P μ F) (c:ℂ) :
    M.FlightPiece ((Ticket.fixed ‖c‖ (norm_nonneg c)).join P) μ (fun u z=>c*F u z) := by
  refine ⟨measurable_const.mul a.m,fun u h=>?_⟩
  simp_rw [enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top,invoice_join,invoice,amount_fixed,ofReal_norm_eq_enorm]
  exact mul_le_mul' le_rfl (a.abs u h)

theorem unmarked_flight_piece (n:ℕ) :
    M.FlightPiece (.unit:M.Ticket n) (Measure.dirac ()) (fun _ _=>1) :=
  ⟨measurable_const,fun u h=>by rw [lintegral_dirac,invoice_unit,enorm_one]⟩

end Model

end UV.OpticalMoment
