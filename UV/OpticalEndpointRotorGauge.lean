import UV.OpticalEndpointRotorOrders

/-! Equivariant sections on the cover. A simultaneous large gauge change multiplies each lifted hopping string only at its ends and fixes the empty charged state. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Rotor
open CircleClock ProbabilityTheory

abbrev Charge := ℤ × Spatial
def action (L : ℝ) (n : Site) (q : List Charge) :=
  omegaPhase ((q.map fun a=>(a.1:ℝ)*(2*π*inner ℝ (omegaTorusInteger n) a.2/L)).sum)

theorem action_norm (L : ℝ) (n : Site) (q : List Charge) : ‖action L n q‖=1 :=
  omega_phase_norm _

theorem action_empty (L : ℝ) (n : Site) : action L n []=1 := by simp [action,omegaPhase]

theorem action_append (L : ℝ) (n : Site) (p q : List Charge) :
    action L n (p++q)=action L n p*action L n q := by
  simp [action,omegaPhase,add_mul,Complex.exp_add]

theorem action_add (L : ℝ) (m n : Site) (q : List Charge) :
    action L (m+n) q=action L m q*action L n q := by
  have a : omegaTorusInteger (m+n)=omegaTorusInteger m+omegaTorusInteger n := by
    ext
    simp [omegaTorusInteger]
  induction q with
  | nil=>simp [action_empty]
  | cons c q ih=>
    rw [show c::q=[c]++q from rfl,action_append,action_append,action_append,ih]
    have h : action L (m+n) [c]=action L m [c]*action L n [c] := by
      simp [action,omegaPhase,a,inner_add_left,←Complex.exp_add]
      congr 1
      ring
    rw [h]
    ring

def chordAt (L : ℝ) (x y : Spatial) (w : Site) := y-x+L • omegaTorusInteger w

theorem pair_link {L : ℝ} (hL : 0<L) (b x y : Spatial) (w n : Site) (q : List Charge) :
    omegaWilsonTwist (b+(2*π) • omegaTorusInteger n) (chordAt L x y w) L*
      action L n ((1,x)::q)=
    omegaWilsonTwist b (chordAt L x y w) L*action L n ((1,y)::q) := by
  have a (z : Spatial) : action L n ((1,z)::q)=omegaGaugeEndpoint n z L*action L n q := by
    rw [show ((1,z):Charge)::q=[(1,z)]++q from rfl,action_append]
    simp [action,omegaGaugeEndpoint]
  rw [a,a,←mul_assoc,←mul_assoc]
  exact congrArg (·*action L n q) (omega_wilson_large_gauge b x y w n hL)

theorem total_selection (q : List Charge) :
    (∫ u in Ioc (0:ℝ) 1,omegaPhase (2*π*((q.map Prod.fst).sum:ℝ)*u))=
      if (q.map Prod.fst).sum=0 then 1 else 0 := neutral_projection _

theorem vacuum_cell : (∫ _x,‖(1:ℂ)‖^2 ∂cube)=1 := by simp

end Rotor

end UV.OpticalMoment
