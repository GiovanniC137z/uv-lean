import UV.OpticalEndpointRotorCell
import UV.OpticalEndpointRotorReserve

/-! Average the full prepared transfer over one Haar cell before normalizing anything. Strict positivity is a consequence of the fixed-holonomy theorem. -/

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

open Rotor UV.FixedShell

variable (L : ℝ) (l : ℤ) (N : ℕ) (d : Preparation)

def rotorVacuum : Term where
  base:=Cell × ℕ × M.History
  μ:=cube.prod (Measure.count.prod M.geometry)
  val q:=d.folded ((M.placed (Rotor.bias L q.1)).kernelAt l N) q.2

theorem rotor_vacuum_good : (M.rotorVacuum L l N d).good :=
  M.average_folded l N d cube (bias_m L)

def fixedValue (x : Cell) := ((M.placed (Rotor.bias L x)).angularVacuum l N d).value

theorem rotor_average :
    Integrable (M.fixedValue L l N d) cube ∧
    (M.rotorVacuum L l N d).value=∫ x,M.fixedValue L l N d x ∂cube := by
  have h:=M.average_folded l N d cube (bias_m L)
  exact ⟨h.integral_prod_left,integral_prod _ h⟩

theorem rotor_positive :
    0<(M.rotorVacuum L l N d).value.re ∧ (M.rotorVacuum L l N d).value.im=0 := by
  let g:=M.fixedValue L l N d
  have z (x : Cell) : 0<(g x).re ∧ (g x).im=0 :=
    (M.placed (Rotor.bias L x)).vacuum_positive l N d
  obtain ⟨i,e⟩:=M.rotor_average L l N d
  rw [e]
  have p : ∀ x,(0:ℝ)<(g x).re:=fun x=>(z x).1
  have r : (∫ x,(g x).re ∂cube)=(∫ x,g x ∂cube).re:=integral_re i
  have m : (∫ x,(g x).im ∂cube)=(∫ x,g x ∂cube).im:=integral_im i
  change 0<(∫ x,g x ∂cube).re ∧ (∫ x,g x ∂cube).im=0
  rw [←r,←m]
  constructor
  · have a : Function.support (fun x=>(g x).re)=univ :=
      eq_univ_of_forall fun x=>(p x).ne'
    apply (integral_pos_iff_support_of_nonneg (fun x=>(p x).le) i.re).mpr
    rw [a,measure_univ]
    exact zero_lt_one
  · rw [show (fun x=>(g x).im)=(fun _=>(0:ℝ)) from funext fun x=>(z x).2,integral_zero]

end Model

end UV.OpticalMoment
