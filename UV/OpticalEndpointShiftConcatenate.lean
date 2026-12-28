import UV.OpticalEndpointShiftWords

/-! Concatenate variable-length hopping records before ordering in physical time. Multiplication and total integer displacement respect the concatenation. -/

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


def trivialMoves : Moves := (0,fun _=>0,fun _=>0)
def oneMove (j:ℤ) (t:ℝ) : Moves := (1,fun _=>j,fun _=>t)

def cascade (u v:Moves) : Moves :=
  (u.1+v.1,fun i=>if i<u.1 then u.2.1 i else v.2.1 (i-u.1),
    fun i=>if i<u.1 then u.2.2 i else v.2.2 (i-u.1))

theorem cascade_m {Ω:Type} [MeasurableSpace Ω] {u v:Ω→Moves} (h:Measurable u) (k:Measurable v) :
    Measurable (fun z=>cascade (u z) (v z)) := by
  refine (h.fst.add k.fst).prodMk ((measurable_pi_lambda _ (fun i=>?_)).prodMk
    (measurable_pi_lambda _ (fun i=>?_)))
  · have l : Measurable (fun z:ℕ × Ω=>(v z.2).2.1 (i-z.1)) :=
      measurable_from_prod_countable_right fun n=>(measurable_pi_apply (i-n)).comp k.snd.fst
    exact Measurable.ite (measurableSet_lt measurable_const h.fst)
      ((measurable_pi_apply i).comp h.snd.fst) (l.comp (h.fst.prodMk measurable_id))
  · have l : Measurable (fun z:ℕ × Ω=>(v z.2).2.2 (i-z.1)) :=
      measurable_from_prod_countable_right fun n=>(measurable_pi_apply (i-n)).comp k.snd.snd
    exact Measurable.ite (measurableSet_lt measurable_const h.fst)
      ((measurable_pi_apply i).comp h.snd.snd) (l.comp (h.fst.prodMk measurable_id))

def totalShift (u:Moves) := ∑ i,increments u i
def markPhase (l:ℤ) (q:M.History) (u:Moves) :=
  ∏ i,M.shift (l*increments u i) q (M.jumpTimes u i)

theorem cascade_total (u v:Moves) : totalShift (cascade u v)=totalShift u+totalShift v := by
  unfold totalShift increments cascade
  dsimp only
  rw [Fin.sum_univ_add]
  simp [Fin.castAdd,Fin.natAdd]

theorem cascade_phase (u v:Moves) (l:ℤ) (q:M.History) :
    M.markPhase l q (cascade u v)=M.markPhase l q u*M.markPhase l q v := by
  unfold markPhase increments jumpTimes cascade
  dsimp only
  rw [Fin.prod_univ_add]
  simp [Fin.castAdd,Fin.natAdd]

theorem clip_shift (l:ℤ) (q:M.History) (t:ℝ) : M.shift l q (M.clip t)=M.shift l q t := by
  simp only [shift,angle,liftAngle,index,M.clip_self (M.clip_in t)]
theorem single_phase (a l:ℤ) (q:M.History) (t:ℝ) :
    M.markPhase l q (oneMove a t)=M.shift (l*a) q t := by
  simp only [markPhase,oneMove,increments,jumpTimes,Fintype.prod_unique,M.clip_shift]

end Model

end UV.OpticalMoment
