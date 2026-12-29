import UV.OpticalEndpointInfiniteCorrections
import UV.OpticalEndpointInfinitePhysical

/-! The temporal correction may depend on both the visit time and the paired frequency. Angular transitions and directional placement factors multiply at that same visit, with no independence assumption. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open Product Model

namespace Fiber
variable {X : Type} [MeasurableSpace X] {n : ℕ} (K : Fiber X n)

variable {b : K.Point ℝ→ℂ}

def decorate (H : K.Vertex) (m : Measurable b)
    {C : ℝ} (c : 0≤C)
    (d : ∀ q : K.Base,K.M.inside q.1→∀ t∈Icc (0:ℝ) K.M.T,∀ k : Spatial,
      ‖b (q,t,k)‖≤C) : K.Vertex where
  value y := b y*H.value y
  m := m.mul H.m
  shift := H.shift
  c := C*H.c
  nn := mul_nonneg c H.nn
  spatial q hq t ht k := by
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (d q hq t ht k) (H.spatial q hq t ht k) (norm_nonneg _) c

def correctAt (i : Fin n) (q : K.Point ℝ) :=
  K.M.temporalFactor q.1.1 q.2.1 (K.k q.1.2.1 i) (q.1.2.2 i)

def fractionAt (i : Fin n) (q : K.Point ℝ) :=
  spatialFactor (K.k q.1.2.1 i) (q.1.2.2 i)

def correctedHop (H : K.Vertex) (i : Fin n) : K.Vertex :=
  K.decorate H (b:=K.correctAt i)
    (K.M.temporal_m measurable_fst.fst measurable_snd.fst
      ((K.k_m i).comp measurable_fst.snd.fst)
      ((measurable_pi_apply i).comp measurable_fst.snd.snd))
    (C:=(2+K.M.a+K.M.T)*exp K.M.a) (by have a:=K.M.ha; have h:=K.M.ht;positivity)
    (fun _ h _ t _=>K.M.correction_cost h t _ _)

def fractionalHop (H : K.Vertex) (i : Fin n) : K.Vertex :=
  K.decorate H (b:=K.fractionAt i)
    (spatial_m ((K.k_m i).comp measurable_fst.snd.fst)
      ((measurable_pi_apply i).comp measurable_fst.snd.snd)) zero_le_one
    (fun _ _ _ _ _=>fraction_cost _ _)

open CircleClock
variable {Z : Type} [MeasurableSpace Z] (U : Fiber (Aug Z) n)

def turn (l : ℤ) : U.Point ℝ→ℂ :=
  Function.uncurry (U.M.shift l) ∘ (fun q=>((q.1.1,q.1.2.1.1),q.2.1))

theorem turn_m (l : ℤ) : Measurable (U.turn l) := by
  let r : U.Point ℝ → U.M.History × ℝ:=fun q=>((q.1.1,q.1.2.1.1),q.2.1)
  have m : Measurable r :=
    (measurable_fst.fst.prodMk measurable_fst.snd.fst.fst).prodMk measurable_snd.fst
  change Measurable (Function.uncurry (U.M.shift l) ∘ r)
  exact (U.M.shift_m l).comp m

def angularHop (l : ℤ) (H : U.Vertex) : U.Vertex :=
  U.decorate H (b:=U.turn l)
    (U.turn_m l) zero_le_one
    (fun q _ t _ _=>(U.M.shift_unit l (q.1,q.2.1.1) t).le)

theorem angular_adj (l : ℤ) (q : U.Point ℝ) :
    U.turn (-l) q=conj (U.turn l q) := U.M.shift_conj l (q.1.1,q.1.2.1.1) q.2.1

end Fiber

end ContinuousLoop

end UV.OpticalMoment
