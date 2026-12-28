import UV.OpticalEndpointRotorContact
import UV.OpticalEndpointRotorGraph
import UV.OpticalEndpointRotorSingleton

/-! An explicit unsplit two-mark contact returning through the same translated spin inverse. It uses a single counted spatial momentum and one harmonic Fourier frequency. -/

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

open Rotor UV.FixedShell Clifford

variable {X : Type} [MeasurableSpace X] {n d : ℕ}

def flatShift (L : ℝ) (q : M.Base (Aug (Cell × X)) n) := Rotor.bias L q.2.1.2.1
theorem flatShift_m (L : ℝ) : Measurable (M.flatShift (X:=X) (n:=n) L) :=
  (bias_m L).comp measurable_snd.fst.snd.fst

theorem attach_spin (L : ℝ) (l : ℤ) {a b : List (Fin n)}
    {F : M.Point (Aug (Cell × X)) ℝ n→ℂ}
    (f : M.Route (Aug (Cell × X)) n true a b M.slab F) (i j : Slot) :
    M.Graph (Aug (Cell × X)) n a b (M.slab.prod Measure.count) (fun q=>
      F q*(M.placed (M.flatShift L q.1)).spinG q.1.1 (M.shift l (M.shared q.1))
        q.2.2 (M.clip q.2.1) (M.clip q.2.1) i j) := by
  let Z:=M.Point (Aug (Cell × X)) ℝ n
  have hp : Measurable (fun q : Z=>M.shared q.1):=M.shared_m.comp measurable_fst
  obtain ⟨H,h⟩:=M.varying_spin_price (p:=fun q : Z=>q.1.1)
    (y:=fun q=>M.flatShift L q.1) ((M.flatShift_m L).comp measurable_fst)
    (fun q=>M.shift l (M.shared q.1)) (fun q=>q.2.2) i j (fun q=>q.2.1) (fun q=>q.2.1)
    hp.fst measurable_snd.snd measurable_snd.fst measurable_snd.fst (M.phase_m l hp)
    (fun q=>M.shift_c l _) (fun q=>M.shift_unit l _)
  have g:=Graph.chain (Route.segment f H)
  rw [h] at g
  exact g

def oneEnd : Mixed 1 := ⟨[0],fun _=>none⟩
def oneChord (i : Fin 3) (Z : Type) [MeasurableSpace Z] : Chord Z 2 := fun _=>rotorLeg i

def flatLoop {L : ℝ} (hL : 0<L) (l : ℤ) (i : Fin 3) (a b : Slot) : M.RotorGraph where
  n:=1
  X:=Unit
  μ:=Measure.dirac ()
  Y:=ℝ × Site
  ν:=M.slab.prod Measure.count
  F q:=(M.shift l (M.shared q.1) q.2.1*M.rotorContact false (L^3) (M.flatShift L)
      (oneChord i _) oneEnd oneEnd a b q)*
    (M.placed (M.flatShift L q.1)).spinG q.1.1 (M.shift l (M.shared q.1))
      q.2.2 (M.clip q.2.1) (M.clip q.2.1) b a
  left:=[0]
  right:=[0]
  graph:=M.attach_spin L l (M.serve_rotor (V:=L^3) (by positivity) false l (M.flatShift_m L)
    (oneChord i _) oneEnd oneEnd rfl a b) b a
  pairL:=by simp [exactList,List.ofFn_succ]
  pairR:=by simp [exactList,List.ofFn_succ]

theorem flat_loop_good {L : ℝ} (hL : 0<L) (l : ℤ) (N : ℕ) (d : Preparation)
    (i : Fin 3) (a b : Slot) : ((M.flatLoop hL l i a b).prepared L l N d).good :=
  (M.flatLoop hL l i a b).trace_integrable L l N d

end Model

end UV.OpticalMoment
