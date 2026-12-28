import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! A direct one-dimensional transport proof for the comparison of
Gaussian projections. Use strictly positive continuous densities,
as is the case for the exponential of a real loop logarithm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

structure Density (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x,0<f x
  int : Integrable f

def prim (f : ℝ → ℝ) (x : ℝ) := (∫ t in Iic (0:ℝ),f t)+(∫ t in (0:ℝ)..x,f t)

variable {f : ℝ → ℝ} (h : Density f)
include h

theorem prim_step (x : ℝ) : HasDerivAt (prim f) (f x) x :=
  (intervalIntegral.integral_hasDerivAt_right (h.cont.intervalIntegrable _ _)
    (h.cont.stronglyMeasurableAtFilter _ _) h.cont.continuousAt).const_add _

theorem prim_strict : StrictMono (prim f) :=
  strictMono_of_hasDerivAt_pos (prim_step h) h.pos

theorem prim_lower : Tendsto (prim f) atBot (𝓝 0) := by
  have ht := intervalIntegral_tendsto_integral_Iic (0:ℝ) (h.int.integrableOn)
    (show Tendsto (fun x : ℝ => x) atBot atBot from tendsto_id)
  have he (x : ℝ) : prim f x=(∫ t in Iic (0:ℝ),f t)-(∫ t in x..0,f t) := by
    rw [prim,intervalIntegral.integral_symm,sub_eq_add_neg]
  rw [funext he]
  simpa only [sub_self] using (tendsto_const_nhds (x:=∫ t in Iic (0:ℝ),f t)).sub ht

theorem prim_upper : Tendsto (prim f) atTop (𝓝 (∫ t,f t)) := by
  have ht := intervalIntegral_tendsto_integral_Ioi (0:ℝ) h.int.integrableOn
    (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  have hh := integral_add_compl (measurableSet_Iic (a:=(0:ℝ))) h.int
  rw [compl_Iic] at hh
  rw [←hh]
  exact tendsto_const_nhds.add ht

theorem prim_range (x : ℝ) : prim f x∈Ioo 0 (∫ t,f t) := by
  have hl : 0≤prim f (x-1) := le_of_tendsto (prim_lower h)
    ((eventually_le_atBot (x-1)).mono fun _ hy => (prim_strict h).monotone hy)
  have hr : prim f (x+1)≤∫ t,f t := ge_of_tendsto (prim_upper h)
    ((eventually_ge_atTop (x+1)).mono fun _ hy => (prim_strict h).monotone hy)
  exact ⟨hl.trans_lt (prim_strict h (by linarith)),(prim_strict h (by linarith)).trans_le hr⟩

theorem total_pos : 0<∫ t,f t :=
  (prim_range h 0).1.trans (prim_range h 0).2

theorem onto {x : ℝ} (hx : x∈Ioo 0 (∫ t,f t)) : x∈range (prim f) := by
  obtain ⟨u,hu⟩ := ((prim_lower h).eventually (eventually_lt_nhds hx.1)).exists
  obtain ⟨v,hv⟩ := ((prim_upper h).eventually (eventually_gt_nhds hx.2)).exists
  exact intermediate_value_univ u v (continuous_iff_continuousAt.mpr
    fun y => (prim_step h y).continuousAt) ⟨hu.le,hv.le⟩

end UV.SlabPhoton

end

/-! Quantile map for two positive densities. Work only in the open
range of the cumulative integral, where its inverse is differentiable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open Function
variable {f g : ℝ → ℝ}

theorem inverse_step (h : Density f) {x : ℝ} (hx : x∈Ioo 0 (∫ t,f t)) :
    HasDerivAt (invFun (prim f)) (f (invFun (prim f) x))⁻¹ x := by
  have he : ∀ᶠ y in 𝓝 x,prim f (invFun (prim f) y)=y :=
    (Ioo_mem_nhds hx.1 hx.2).mono fun _ hy => invFun_eq (onto h hy)
  have hc : ContinuousAt (invFun (prim f)) x := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have ha' := prim_strict h ha
      rw [he.self_of_nhds] at ha'
      filter_upwards [he,eventually_gt_nhds ha'] with y hy hy'
      apply (prim_strict h).lt_iff_lt.mp
      rwa [hy]
    · intro a ha
      have ha' := prim_strict h ha
      rw [he.self_of_nhds] at ha'
      filter_upwards [he,eventually_lt_nhds ha'] with y hy hy'
      apply (prim_strict h).lt_iff_lt.mp
      rwa [hy]
  exact HasDerivAt.of_local_left_inverse hc (prim_step h _) (h.pos _).ne' he

def ratio (f g : ℝ → ℝ) := (∫ x,g x)/(∫ x,f x)
def push (f g : ℝ → ℝ) (x : ℝ) := invFun (prim g) (ratio f g*prim f x)

theorem ratio_pos (hf : Density f) (hg : Density g) : 0<ratio f g :=
  div_pos (total_pos hg) (total_pos hf)

theorem ratio_id (hf : Density f) (g : ℝ → ℝ) :
    ratio f g*(∫ x,f x)=(∫ x,g x) := div_mul_cancel₀ _ (total_pos hf).ne'

theorem push_step (hf : Density f) (hg : Density g) (x : ℝ) :
    HasDerivAt (push f g) (ratio f g*f x/g (push f g x)) x := by
  have hp := ratio_pos hf hg
  have hy : ratio f g * prim f x ∈ Ioo 0 (∫ t,g t) :=
    ⟨mul_pos hp (prim_range hf x).1,(mul_lt_mul_of_pos_left
      (prim_range hf x).2 hp).trans_eq (ratio_id hf g)⟩
  have hd := (inverse_step hg hy).comp x ((prim_step hf x).const_mul (ratio f g))
  rw [div_eq_mul_inv,mul_comm]
  exact hd

end UV.SlabPhoton

end

/-! The one-dimensional midpoint inequality. Compare the cumulative
integral at the transported midpoint by its derivative. This avoids
any appeal to an external variance or convexity theorem. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

theorem mean_slope {a b c r : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hr : 0<r) (h : a*b≤c^2) :
    Real.sqrt r*a ≤ c*((1+r*a/b)/2) := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = a*b*(r*a/b) := by rw [mul_pow,Real.sq_sqrt hr.le];field_simp <;> ring
    _ ≤ c^2*(r*a/b) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1-r*a/b)]) (sq_nonneg _)

variable {f g h : ℝ → ℝ} (hf : Density f) (hg : Density g) (hh : Density h)
    (hm : ∀ x y,f x*g y≤h ((x+y)/2)^2)

def excess (f g h : ℝ → ℝ) (x : ℝ) :=
  prim h ((x+push f g x)/2)-Real.sqrt (ratio f g)*prim f x

include hf hg hh hm
theorem excess_mono : Monotone (excess f g h) := by
  have hd (x : ℝ) : HasDerivAt (excess f g h)
      (h ((x+push f g x)/2)*((1+ratio f g*f x/g (push f g x))/2)-
        Real.sqrt (ratio f g)*f x) x :=
    ((prim_step hh _).comp x (((hasDerivAt_id' x).fun_add (push_step hf hg x)).div_const 2)).fun_sub
      ((prim_step hf x).const_mul _)
  apply monotone_of_hasDerivAt_nonneg hd
  intro x
  exact sub_nonneg.mpr (mean_slope (hf.pos _) (hg.pos _) (hh.pos _) (ratio_pos hf hg) (hm _ _))

theorem midpoint_line : (∫ x,f x)*(∫ x,g x)≤(∫ x,h x)^2 := by
  have he (x : ℝ) : 0≤excess f g h x := by
    have ht := (prim_lower hf).const_mul (Real.sqrt (ratio f g))
    rw [mul_zero] at ht
    have hz := ht.neg
    rw [neg_zero] at hz
    apply le_of_tendsto hz
    filter_upwards [eventually_le_atBot x] with y hy
    apply le_trans _ (excess_mono hf hg hh hm hy)
    simp only [excess,sub_eq_add_neg]
    exact le_add_of_nonneg_left (prim_range hh _).1.le
  have hu : Real.sqrt (ratio f g)*(∫ x,f x) ≤ ∫ x,h x := by
    refine le_of_tendsto ((prim_upper hf).const_mul _) (.of_forall fun x => ?_)
    exact (sub_nonneg.mp (he x)).trans (prim_range hh _).2.le
  have hc := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (total_pos hf).le) hu 2
  rw [mul_pow,Real.sq_sqrt (ratio_pos hf hg).le,pow_two,←mul_assoc,ratio_id hf g,mul_comm] at hc
  exact hc

end UV.SlabPhoton

end

