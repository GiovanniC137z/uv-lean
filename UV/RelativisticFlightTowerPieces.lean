import UV.RelativisticFlightTowerPrice

/-! Absolute integrability before cancellation, compatible with arbitrary bounded test factors and products sharing the same photons. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}
variable (D:Hop)
open UV.FixedShell
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {P Q R:Fee n}

theorem invoice_unit (a:ℝ) (u:Modes Photon n):invoice M Fee.empty a u=1:=by
  rw [invoice,Fee.zero_ends,ENNReal.ofReal_one]
theorem finite (P:Fee n) (a:ℝ) (u:Modes Photon n):invoice M P a u≠⊤:=ENNReal.ofReal_ne_top

structure Piece {Y:Type} [MeasurableSpace Y] (P:Fee n)
    (ρ:Measure Y) (F:Modes Photon n→Y→ℂ):Prop where
  m:Measurable (Function.uncurry F)
  abs:∀ u a,0<a→a≤P.gain→(∫⁻ y,‖F u y‖ₑ ∂ρ)≤ invoice M P a u

variable {F:Modes Photon n→X→ℂ} {G:Modes Photon n→Y→ℂ}
omit [SFinite μ] in
theorem combine_flight_piece (a:Piece M P μ F) (c:Piece M Q ν G) :
    Piece M (P.join Q) (μ.prod ν) (fun u z=> F u z.1*G u z.2) := by
  refine ⟨(a.m.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (c.m.comp (measurable_fst.prodMk measurable_snd.snd)),fun u t h w=>?_⟩
  simp_rw [enorm_mul]
  rw [invoice_join]
  refine le_trans ?_ (mul_le_mul' (a.abs u t h (Fee.both w).1) (c.abs u t h (Fee.both w).2))
  exact le_of_eq (lintegral_prod_mul (a.m.comp (measurable_prodMk_left (x:=u))).enorm.aemeasurable
    (c.m.comp (measurable_prodMk_left (x:=u))).enorm.aemeasurable)

omit [SFinite μ] in
theorem scalar_flight_piece (a:Piece M P μ F) (c:ℂ) :
    Piece M ((Fee.scalar ‖c‖ (norm_nonneg c)).join P) μ (fun u z=>c*F u z) := by
  refine ⟨measurable_const.mul a.m,fun u t h w=>?_⟩
  simp_rw [enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top,invoice_join,invoice,Fee.flat,ofReal_norm_eq_enorm]
  exact mul_le_mul' le_rfl (a.abs u t h (Fee.both w).2)

theorem unmarked_flight_piece (n:ℕ) :
    Piece M (.empty:Fee n) (Measure.dirac ()) (fun _ _=>1) :=
  ⟨measurable_const,fun u t _ _=>by rw [lintegral_dirac,invoice_unit,enorm_one]⟩
def restrictedFlight (D:Modes Photon n × X→ℂ) (F:Modes Photon n→X→ℂ) (u:Modes Photon n) (x:X):=
  D (u,x)*F u x

omit [SFinite μ] in
theorem flight_restrict (h:Piece M P μ F) {D:Modes Photon n × X→ℂ} (e:Measurable D)
    (r:∀ x,‖D x‖≤1):Piece M P μ (restrictedFlight D F):=by
  refine ⟨e.mul h.m,fun u a h' g=>(lintegral_mono fun x=>?_).trans (h.abs u a h' g)⟩
  simp only [restrictedFlight,enorm_mul]
  apply mul_le_of_le_one_left'
  rw [←ofReal_norm_eq_enorm,ENNReal.ofReal_le_one]
  exact r _

end Visits
end Tower
end Model
end UV.OpticalMoment
