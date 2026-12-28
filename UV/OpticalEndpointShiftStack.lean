import UV.OpticalEndpointShiftActualLoop

/-! Automatic insertion of both hops and every internal flip on each additional cycle, at the actual time variable of that cycle. -/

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
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Product.Ports
variable {Ω:Type} [MeasurableSpace Ω] {d n:ℕ}

def stack : (n:ℕ)→(Fin n→Moves)→Moves
  | 0,_=>trivialMoves
  | n+1,f=>cascade (f 0) (stack n (f ∘ Fin.succ))

theorem stack_m (n:ℕ) (f:Ω→Fin n→Moves) (m:∀ i,Measurable (fun x=>f x i)) :
    Measurable (fun x=>stack n (f x)) := by
  induction n with
  | zero=>exact measurable_const
  | succ n ih=>exact cascade_m (m 0) (ih (fun x=>f x ∘ Fin.succ) (fun i=>m i.succ))

theorem stack_phase (l:ℤ) (q:M.History) (n:ℕ) (f:Fin n→Moves) :
    M.markPhase l q (stack n f)=∏ i,M.markPhase l q (f i) := by
  induction n with
  | zero=>simp [stack,trivialMoves,markPhase]
  | succ n ih=>rw [stack,M.cascade_phase,ih,Fin.prod_univ_succ];rfl

theorem stack_total (n:ℕ) (f:Fin n→Moves) :
    totalShift (stack n f)=∑ i,totalShift (f i) := by
  induction n with
  | zero=>simp [stack,trivialMoves,totalShift]
  | succ n ih=>rw [stack,cascade_total,ih,Fin.sum_univ_succ];rfl

theorem cycleMoves_m {u:Ω→Cycle} {t:Ω→ℝ} (a:Measurable u) (b:Measurable t) :
    Measurable (fun x=>cycleMoves (u x) (t x)) := by
  have j:Measurable (fun i:Bool=>direction i) := measurable_of_countable _
  have p:Measurable (fun i:Bool=>orientation i) := measurable_of_countable _
  have k:Measurable (fun i:Bool=>orientation (!i)) := measurable_of_countable _
  unfold cycleMoves
  apply cascade_m
  · exact measurable_const.prodMk ((measurable_pi_lambda _ (fun _=>p.comp a.fst)).prodMk
      (measurable_pi_lambda _ fun _=>b))
  apply cascade_m
  · exact measurable_const.prodMk ((measurable_pi_lambda _ (fun _=>k.comp a.fst)).prodMk
      (measurable_pi_lambda _ fun _=>a.snd.fst))
  exact a.snd.snd.snd.fst.prodMk ((j.comp a.fst).prodMk a.snd.snd.snd.snd)

def activeMoves (u:Moves) (z:Rings n) (y:Plane (d+n)) :=
  cascade u (stack n (fun i=>cycleMoves (z i) (y (Fin.natAdd d i))))

theorem active_m {u:Ω→Moves} {z:Ω→Rings n} {y:Ω→Plane (d+n)}
    (a:Measurable u) (b:Measurable z) (c:Measurable y) :
    Measurable (fun x=>activeMoves (u x) (z x) (y x)) :=
  cascade_m a (stack_m n (fun x i=>cycleMoves (z x i) (y x (Fin.natAdd d i)))
    (fun i=>cycleMoves_m ((measurable_pi_apply i).comp b)
      ((measurable_pi_apply (Fin.natAdd d i)).comp c)))

end Model

end UV.OpticalMoment
