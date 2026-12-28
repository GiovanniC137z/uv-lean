import UV.ZeroMassFunctional
import UV.ZeroMassStieltjes
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Work on the compact spectrum of the bounded inverse, with a continuous extension at zero. The clamp extends the parameter maps to negative arguments for integration. It never changes the integrands on the positive ray. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Real
variable {gap : ℝ} (D : Massive E gap)

def Massive.fiber (s : ℝ) : C(spectrum ℝ D.base,ℝ) :=
  ⟨_, (D.ratio_cont (le_max_right s 0)).restrict⟩

theorem Massive.fiber_cont : Continuous D.fiber := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × spectrum ℝ D.base =>
    (p.2.val:ℝ) / (1 + max p.1 0 * p.2.val))
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro p
  exact (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (le_max_right _ _) (D.bounds p.2.property).1)).ne'

def Massive.res (s : ℝ) := D.R (le_max_right s 0)

omit [CompleteSpace E] in
theorem Massive.res_eq {s : ℝ} (hs : 0≤s) : D.res s = D.R hs := by
  unfold res
  congr
  exact max_eq_left hs

theorem Massive.eval_res (s : ℝ) :
    cfcL (R:=ℝ) D.base_star (D.fiber s) = D.res s :=
  (cfc_eq_cfcL D.base_star (D.ratio_cont (le_max_right s 0))).symm.trans
    (D.ratio_operator _).symm

theorem Massive.res_cont : Continuous D.res := by
  rw [show D.res = fun s => cfcL (R:=ℝ) D.base_star (D.fiber s) from
    funext fun s => (D.eval_res s).symm]
  exact (cfcL (R:=ℝ) D.base_star).continuous.comp D.fiber_cont

theorem Massive.fiber_norm {s : ℝ} (hs : 0≤s) :
    ‖D.fiber s‖ ≤ (gap+s)⁻¹ := by
  have hg := D.pos
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro x
  obtain ⟨hx,hu⟩ := D.bounds x.property
  change ‖x.val / (1+max s 0*x.val)‖ ≤ _
  rw [max_eq_left hs,Real.norm_of_nonneg (by positivity),←one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [←one_div,le_div_iff₀ hg] at hu
  linarith

def Massive.stieltjes (q t : ℝ) := (√t)⁻¹ • D.fiber (q+t)

theorem Massive.stieltjes_integrable {q : ℝ} (hq : 0≤q) :
    IntegrableOn (D.stieltjes q) (Ioi 0) := by
  have hi := (inverse_scalar (add_pos_of_pos_of_nonneg D.pos hq)).1
  have hc : AEStronglyMeasurable (D.stieltjes q) (volume.restrict (Ioi 0)) :=
    measurable_id.sqrt.inv.aestronglyMeasurable.smul
      (D.fiber_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  apply hi.mono' hc
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [stieltjes,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)),add_assoc]
  exact mul_le_mul_of_nonneg_left (D.fiber_norm (add_nonneg hq (le_of_lt ht)))
    (inv_nonneg.mpr (sqrt_nonneg _))

end UV.MassShell