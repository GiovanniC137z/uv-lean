import UV.ThermalDuhamelIdentity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace UV.VariationFinish

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

/-- The shifted generator is B = A − M·1. -/
def heat (B : E) (t : ℝ) := NormedSpace.exp ℝ ((-t) • B)

theorem heat_cont : Continuous (fun p : E × ℝ => heat p.1 p.2) :=
  NormedSpace.exp_continuous.comp (continuous_snd.neg.smul continuous_fst)

theorem heat_time (B : E) : Continuous (heat B) :=
  NormedSpace.exp_continuous.comp (continuous_id.neg.smul continuous_const)

omit [CompleteSpace E] in
@[simp] theorem heat_zero (B : E) : heat B 0 = 1 := by
  simp [heat,NormedSpace.exp_zero]

def insertion (A B V : E) (r : ℝ) :=
  ∫ t in (0:ℝ)..r, heat A (r-t) * V * heat B t

theorem insertion_cont (r : ℝ) :
    Continuous (fun p : E × E × E => insertion p.1 p.2.1 p.2.2 r) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
  exact ((heat_cont.comp (continuous_fst.fst.prodMk
    (continuous_const.sub continuous_snd))).mul continuous_fst.snd.snd).mul
    (heat_cont.comp (continuous_fst.snd.fst.prodMk continuous_snd))

theorem intertwine (A B C : E) (r : ℝ) :
    C * heat B r - heat A r * C = insertion A B (A*C-C*B) r := by
  have hd (t : ℝ) : HasDerivAt (fun v => heat A (r-v) * C * heat B v)
      (heat A (r-t) * (A*C-C*B) * heat B t) t := by
    have h1 : HasDerivAt (fun v => heat A (r-v)) (heat A (r-t)*A) t := by
      simpa [heat,Function.comp_def] using (hasDerivAt_exp_smul_const A (-(r-t))).scomp t
        (((hasDerivAt_id' t).const_sub r).neg)
    have h2 : HasDerivAt (fun v => heat B v) (-(B * heat B t)) t := by
      simpa [heat,Function.comp_def] using (hasDerivAt_exp_smul_const' B (-t)).scomp t
        ((hasDerivAt_id' t).neg)
    convert (h1.mul_const C).mul h2 using 1
    noncomm_ring
  have hc : Continuous (fun t => heat A (r-t) * (A*C-C*B) * heat B t) :=
    (((heat_time A).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (heat_time B)
  unfold insertion
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  simp

theorem heat_difference (A B : E) (r : ℝ) :
    heat A r - heat B r = - insertion A B (A-B) r := by
  simpa using congrArg Neg.neg (intertwine A B 1 r)

theorem duhamel {B : ℝ → E} {V : E} {x : ℝ} (hb : HasDerivAt B V x) (r : ℝ) :
    HasDerivAt (fun z => heat (B z) r) (-insertion (B x) (B x) V r) x := by
  have h1 := hb.continuousAt.tendsto.comp (show Tendsto (fun t => x + t)
      (𝓝[≠] (0:ℝ)) (𝓝 x) by
    simpa only [add_zero] using (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) from nhdsWithin_le_nhds).const_add x)
  have h2 := hasDerivAt_iff_tendsto_slope_zero.mp hb
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine ((insertion_cont (E:=E) r).continuousAt.tendsto.comp
    (h1.prodMk_nhds (tendsto_const_nhds.prodMk_nhds h2))).neg.congr' ?_
  filter_upwards with t
  simp only [Function.comp_apply,heat_difference,smul_neg,insertion,← intervalIntegral.integral_smul,
    mul_smul_comm,smul_mul_assoc]

end UV.VariationFinish
