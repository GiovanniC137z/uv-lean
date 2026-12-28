import UV.OpticalEndpointHopDensity

/-! Expanded Tonelli expression for any finite number of strings. The word length is summed independently in every gap of the marked word. -/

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
open Hopping

def lengthSum : (d:ℕ)→((Fin d→Tape)→ℝ≥0∞)→ℝ≥0∞
  | 0,f=>f (fun i=>Fin.elim0 i)
  | d+1,f=>∑' n,∫⁻ x,lengthSum d (fun y=>f (Fin.cons (encode n x) y)) ∂M.visitTimes n

theorem length_factor {c:ℝ≥0∞} (hc:c≠⊤) (d:ℕ) (f:(Fin d→Tape)→ℝ≥0∞) :
    M.lengthSum d (fun z=>c*f z)=c*M.lengthSum d f := by
  induction d with
  | zero=>rfl
  | succ d ih=>
    rw [lengthSum,lengthSum,←ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    rw [←lintegral_const_mul' _ _ hc]
    apply lintegral_congr
    intro x
    exact ih (fun y=>f (Fin.cons (encode n x) y))

def timeBill {d:ℕ} (z:Fin d→Tape) := ∏ i,M.tapeCost (z i)

theorem bill_nn {d:ℕ} (z:Fin d→Tape) : 0≤M.timeBill z :=
  Finset.prod_nonneg fun _ _=>M.tape_nonneg _

theorem bill_add {d:ℕ} (n:ℕ) (x:Fin n→ℝ) (z:Fin d→Tape) :
    M.timeBill (d:=d+1) (Fin.cons (encode n x) z) = M.costTimes n x*M.timeBill z := by
  rw [timeBill,Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  have h : M.tapeCost (encode n x)=M.costTimes n x := by
    change M.costTimes n (timesAt n (encode n x).2)=_
    rw [Hopping.recover]
  rw [h];rfl

theorem all_lengths (h:2*|M.g|<M.m) {d:ℕ} {f:(Fin d→Tape)→ℝ≥0∞} (m:Measurable f) :
    (∫⁻ z,f z ∂tuples M.strings d)=M.lengthSum d (fun z=>ENNReal.ofReal (M.timeBill z)*f z) := by
  letI:=M.strings_finite h
  induction d with
  | zero=>
    rw [tuples,Measure.pi_of_empty _ (fun i=>Fin.elim0 i),lintegral_dirac' _ m,lengthSum]
    simp [timeBill]
  | succ d ih=>
    let u:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (d+1)=>Tape) 0
    have a:=(measurePreserving_piFinSuccAbove (fun _:Fin (d+1)=>M.strings) 0).symm
    have b:=m.comp u.symm.measurable
    have c : Measurable (fun q:Tape × (Fin d→Tape)=>f (Fin.cons q.1 q.2)) := by
      simpa [u,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv] using b
    have e : (∫⁻ z,f z ∂tuples M.strings (d+1))=
        ∫⁻ y, ∫⁻ z,f (Fin.cons y z) ∂tuples M.strings d ∂M.strings := by
      unfold tuples
      rw [←a.map_eq,lintegral_map m a.measurable]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Fin.insertNth_zero,Equiv.coe_fn_mk]
      exact lintegral_prod _ c.aemeasurable
    rw [e,M.all_times (f:=fun y=>∫⁻ z,f (Fin.cons y z) ∂tuples M.strings d)
      c.lintegral_prod_right',lengthSum]
    apply tsum_congr
    intro n
    apply lintegral_congr
    intro x
    dsimp only
    have j : Measurable (fun z:Fin d→Tape=>f (Fin.cons (encode n x) z)) :=
      c.comp (measurable_const.prodMk measurable_id)
    rw [ih j,←M.length_factor ENNReal.ofReal_ne_top]
    congr 1
    funext z
    rw [M.bill_add,ENNReal.ofReal_mul (M.costTimes_nn _ _),mul_assoc]

end Model

end UV.OpticalMoment
