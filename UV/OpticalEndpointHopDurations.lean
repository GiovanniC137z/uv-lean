import UV.OpticalEndpointHopGround
import UV.ContinueOrderedHopMeasure

/-! Actual unmarked hop times have slab Lebesgue measure at each visit. Leave both external intervals free and integrate just the consecutive internal decays. -/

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

def bareDecay (x y:ℝ) := exp (-M.m*|x-y|)

theorem bareDecay_range (x y:ℝ) : 0<M.bareDecay x y ∧ M.bareDecay x y≤1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr M.hm.le)
    (abs_nonneg _))⟩

theorem bareDecay_int (s:ℝ) : (∫⁻ t, ENNReal.ofReal (M.bareDecay t s) ∂M.slab)≤ENNReal.ofReal (2/M.m) := by
  have m:=orderedHop_time_mass M.hm
  have h : Integrable (fun t:ℝ=>exp (-M.m*|t|)) :=
    Integrable.of_integral_ne_zero (m ▸ (by have:=M.hm;positivity : 2/M.m≠0))
  refine (lintegral_mono_set (s:=Ioc 0 M.T) (t:=Set.univ) (subset_univ _) (f:=fun t:ℝ=>ENNReal.ofReal (M.bareDecay t s))).trans ?_
  rw [Measure.restrict_univ,←m,ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ (fun _=>(exp_pos _).le))]
  exact (lintegral_add_right_eq_self (fun t:ℝ=>ENNReal.ofReal (exp (-M.m*|t|))) (-s)).le

def firstHop : (n:ℕ)→ℝ→(Fin n→ℝ)→ℝ
  | 0,t,_=>t
  | _+1,_,x=>x 0

theorem firstHop_m {Ω:Type} [MeasurableSpace Ω] {n:ℕ} {t:Ω→ℝ} {x:Ω→Fin n→ℝ}
    (a:Measurable t) (b:Measurable x) : Measurable (fun z=>firstHop n (t z) (x z)) := by
  cases n
  · exact a
  · exact (measurable_pi_apply 0).comp b

def costTimes : (n:ℕ)→(Fin n→ℝ)→ℝ
  | 0,_=>1
  | n+1,x=>|M.g| * M.bareDecay (x 0) (firstHop n (x 0) (x ∘ Fin.succ))*costTimes n (x ∘ Fin.succ)

theorem costTimes_nn (n:ℕ) (x:Fin n→ℝ) : 0≤M.costTimes n x := by
  induction n with
  | zero=>exact zero_le_one
  | succ n ih=>exact mul_nonneg (mul_nonneg (abs_nonneg _) (M.bareDecay_range _ _).1.le) (ih _)

theorem costTimes_m (n:ℕ) : Measurable (M.costTimes n) := by
  induction n with
  | zero=>exact measurable_const
  | succ n ih=>
    have b : Measurable (fun x:Fin (n+1)→ℝ=>x ∘ Fin.succ) :=
      measurable_pi_lambda _ (fun i=>measurable_pi_apply i.succ)
    have t:=measurable_pi_apply (X:=fun _ : Fin (n+1)=>ℝ) (0:Fin (n+1))
    exact (measurable_const.mul (measurable_const.mul
      (t.sub (firstHop_m t b)).abs).exp).mul (ih.comp b)

abbrev visitTimes (n:ℕ) := tuples M.slab n

def durationMass (n:ℕ) := ∫⁻ x,ENNReal.ofReal (M.costTimes n x) ∂M.visitTimes n

theorem duration_zero : M.durationMass 0=1 := by
  simp [durationMass,costTimes,visitTimes,tuples,Measure.pi_empty_univ]

theorem duration_step (n:ℕ) : M.durationMass (n+1)=
    ∫⁻ x, ∫⁻ t, ENNReal.ofReal (|M.g| * M.bareDecay t (firstHop n t x)*M.costTimes n x)
      ∂M.slab ∂M.visitTimes n := by
  let f (u:ℝ × (Fin n→ℝ)) :=
    ENNReal.ofReal (|M.g| * M.bareDecay u.1 (firstHop n u.1 u.2)*M.costTimes n u.2)
  have m : Measurable f := ((measurable_const.mul (measurable_const.mul
    (measurable_fst.sub (firstHop_m measurable_fst measurable_snd)).abs).exp).mul
      ((M.costTimes_m n).comp measurable_snd)).ennreal_ofReal
  rw [←lintegral_prod_symm f m.aemeasurable]
  have a:=(measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>M.slab) 0).symm
  unfold durationMass visitTimes tuples
  rw [←a.map_eq,lintegral_map (M.costTimes_m _).ennreal_ofReal a.measurable]
  apply lintegral_congr
  intro z
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.insertNth_zero,Equiv.coe_fn_mk,costTimes,Fin.cons_zero,Function.comp_def,Fin.cons_succ]
  rfl

end Model

end UV.OpticalMoment
