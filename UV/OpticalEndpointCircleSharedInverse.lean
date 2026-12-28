import UV.OpticalEndpointCircleTwist

/-! Scalar and four-slot propagator entries on the same history as the determinant. The arguments include independent live times of a split trace. -/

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
open UV.FixedShell Clifford

variable {Ω : Type} [MeasurableSpace Ω] {q : Ω→M.History}
  (l : ℤ) {k : Ω→Site} {t s : Ω→ℝ}

theorem phase_m (hq : Measurable q) :
    Measurable (Function.uncurry (fun u=>M.shift l (q u))) :=
  chart (f:=M.shift l) (g:=fun p : Ω×ℝ=>q p.1) (k:=Prod.snd) (M.shift_m l)
    (hq.comp measurable_fst) measurable_snd

theorem scalar_shifted (hq : Measurable q) (hk : Measurable k) (ht : Measurable t)
    (hs : Measurable s) (i j : Bool) :
    ∃ H : M.Mask (fun u=>(q u).1),H.value=fun u=>
      M.G (q u).1 (M.shift l (q u)) (k u) i j (M.clip (t u)) (M.clip (s u)) :=
  M.flight_price (fun u=>(q u).1) (fun u=>M.shift l (q u)) k i j t s hq.fst hk ht hs
    (M.phase_m l hq) (fun u=>M.shift_c l (q u)) (fun u=>M.shift_unit l (q u))

theorem spin_shifted (hq : Measurable q) (hk : Measurable k) (ht : Measurable t)
    (hs : Measurable s) (i j : Slot) :
    ∃ H : M.Mask (fun u=>(q u).1),H.value=fun u=>
      M.spinG (q u).1 (M.shift l (q u)) (k u) (M.clip (t u)) (M.clip (s u)) i j :=
  M.spin_price (p:=fun u=>(q u).1) (fun u=>M.shift l (q u)) k i j t s hq.fst hk ht hs
    (M.phase_m l hq) (fun u=>M.shift_c l (q u)) (fun u=>M.shift_unit l (q u))

end Model

end UV.OpticalMoment
