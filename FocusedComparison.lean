import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Function.L2Space
import UV.ContinueCompressedModesDeterminant
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Average
import UV.HeatLinkChiralKernel
import Mathlib.Topology.MetricSpace.HausdorffDistance
import UV.ExponentialTail
import UV.ZeroHeatLift
import UV.ContinueWilsonSpinNorm
import UV.HeatLinkMaxwellField
import UV.RelativeChordFrame
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.HeineCantor
import UV.ZeroHeatRestore
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import UV.HeatLinkMaxwellCovariance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import UV.ContinueCurvatureGaussian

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
    (eventually_mem_set.mpr (Ioo_mem_nhds hx.1 hx.2)).mono fun _ hy => invFun_eq (onto h hy)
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
    _ = a*b*(r*a/b) := by rw [mul_pow,Real.sq_sqrt hr.le];field_simp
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

/-! Finite Gaussian coordinates. The class of densities bounded by
a multiple of the broader Gaussian is closed under marginalization.
All integral comparisons below use Lebesgue measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open MeasureTheory.Measure
abbrev Cube (n : ℕ) := Fin n → ℝ
def broad (x : ℝ) := Real.exp (-(1/4:ℝ)*x^2)
variable {n : ℕ}

def wide (x : Cube n) := ∏ i,broad (x i)

theorem broad_int : Integrable broad := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
theorem wide_int (n : ℕ) : Integrable (wide (n:=n)) :=
  Integrable.fintype_prod (fun _ => broad_int)

theorem wide_pos (x : Cube n) : 0<wide x := Finset.prod_pos (fun _ _ => Real.exp_pos _)

theorem wide_le (x : Cube n) : wide x≤1 := by
  exact Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le) fun _ _ =>
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))

structure Light (f : Cube n → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x,0<f x
  dom : ∃ C : ℝ,0≤C ∧ ∀ x,f x≤C*wide x

theorem light_int {f : Cube n → ℝ} (h : Light f) : Integrable f := by
  obtain ⟨C,_,hc⟩ := h.dom
  exact ((wide_int _).const_mul C).mono' h.cont.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (h.pos x).le]
    exact hc x)

def splice (p : ℝ × Cube n) : Cube (n+1) := Fin.cons p.1 p.2

theorem splice_cont (n : ℕ) : Continuous (splice (n:=n)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [splice]
    exact continuous_fst
  · simp [splice]
    fun_prop

theorem splice_preserve (n : ℕ) : MeasurePreserving (splice (n:=n)) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm =
      (splice (n:=n) : ℝ × Cube n → Cube (n+1)) := by
    funext p
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq,splice]
  rw [←he]
  exact h

theorem splice_wide (x : Cube n) (t : ℝ) : wide (splice (t,x))=broad t*wide x := by
  simp only [wide,Fin.prod_univ_succ,splice,Fin.cons_zero,Fin.cons_succ]

def marg (f : Cube (n+1) → ℝ) (x : Cube n) := ∫ t,f (splice (t,x))

variable {f : Cube (n+1) → ℝ} (h : Light f)
include h

theorem slice_density (x : Cube n) : Density (fun t => f (splice (t,x))) := by
  have hc : Continuous (fun t => f (splice (t,x))) :=
    h.cont.comp ((splice_cont n).comp (continuous_id.prodMk continuous_const))
  obtain ⟨C,hC,hb⟩ := h.dom
  refine ⟨hc,fun _ => h.pos _,((broad_int.const_mul C).mul_const (wide x)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)⟩
  rw [Real.norm_of_nonneg (h.pos _).le, mul_assoc,← splice_wide]
  exact hb _

end UV.SlabPhoton

end

/-! A midpoint comparison survives each integration of one coordinate.
The Gaussian domination justifies all passages to these marginals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {f : Cube (n+1) → ℝ} (hf : Light f)

include hf
theorem marg_cont : Continuous (marg f) := by
  obtain ⟨C,hC,hb⟩ := hf.dom
  rw [continuous_iff_continuousAt]
  intro x
  refine continuousAt_of_dominated (F:=fun y t => f (splice (t,y))) (bound:=fun t => C*broad t)
    (.of_forall fun y => (slice_density hf y).cont.aestronglyMeasurable)
    (.of_forall fun y => ae_of_all _ fun t => ?_) (broad_int.const_mul _) ?_
  · rw [Real.norm_of_nonneg (hf.pos _).le]
    apply (hb _).trans
    rw [splice_wide,←mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg hC (Real.exp_pos _).le) (wide_le _)
  exact ae_of_all _ fun t => (hf.cont.comp ((splice_cont n).comp
    ((continuous_const (y:=t)).prodMk continuous_id))).continuousAt

theorem marg_light : Light (marg f) := by
  obtain ⟨C,hC,hb⟩ := hf.dom
  refine ⟨marg_cont hf,fun x => total_pos (slice_density hf x),
    C*(∫ t,broad t),mul_nonneg hC (integral_nonneg fun _ => (Real.exp_pos _).le),fun x => ?_⟩
  rw [←integral_const_mul,←integral_mul_const]
  apply integral_mono (slice_density hf x).int ((broad_int.const_mul C).mul_const (wide x))
  intro t
  dsimp only
  rw [mul_assoc,←splice_wide]
  exact hb _

theorem marg_integral : (∫ x,marg f x)=∫ x,f x := by
  have hp := splice_preserve n
  have hi : Integrable (fun p : ℝ × Cube n => f (splice p)) :=
    hp.integrable_comp_of_integrable (light_int hf)
  unfold marg
  rw [← integral_prod_symm _ hi]
  have he := integral_map hp.measurable.aemeasurable
    (hf.cont.aestronglyMeasurable (μ:=Measure.map splice (volume (α:=ℝ × Cube n))))
  rw [hp.map_eq] at he
  exact he.symm

omit hf
def midpoint {n : ℕ} (x y : Cube n) := fun i => (x i+y i)/2

theorem splice_mid (x y : Cube n) (r s : ℝ) :
    midpoint (splice (r,x)) (splice (s,y))=splice ((r+s)/2,midpoint x y) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [midpoint,splice]

theorem mass_empty (f : Cube 0 → ℝ) : (∫ x,f x)=f 0 := by
  have he : f=fun _ => f 0 := funext fun _ => congrArg f (Subsingleton.elim _ _)
  calc
    _ = ∫ _ : Cube 0,f 0 := congrArg (fun g : Cube 0 → ℝ => ∫ x,g x) he
    _ = f 0 := by
      have hh : (volume : Measure (Cube 0)) univ=1 :=
        Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
      simp only [integral_const,measureReal_def,hh,ENNReal.toReal_one,one_smul]

theorem midpoint_cube {n : ℕ} {f g h : Cube n → ℝ} (hf : Light f) (hg : Light g)
    (hh : Light h) (hm : ∀ x y,f x*g y ≤ h (midpoint x y)^2) :
    (∫ x,f x)*(∫ x,g x)≤(∫ x,h x)^2 := by
  induction n with
  | zero =>
    rw [mass_empty,mass_empty,mass_empty]
    simpa only [show midpoint (0:Cube 0) 0=0 from Subsingleton.elim _ _] using hm 0 0
  | succ n ih =>
    rw [←marg_integral hf,←marg_integral hg,←marg_integral hh]
    apply ih (marg_light hf) (marg_light hg) (marg_light hh)
    intro x y
    exact midpoint_line (slice_density hf x) (slice_density hg y)
      (slice_density hh (midpoint x y)) fun r s => by simpa only [splice_mid] using hm (splice (r,x)) (splice (s,y))

end UV.SlabPhoton

end

/-! Real coordinates in the free Gaussian metric. The mixed estimate
will use the joint metric of the horizontal transverse block and
the instantaneous temporal block. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ}
def quad (u : Cube n) := ∑ i,u i^2
def probe (u x : Cube n) := ∑ i,u i*x i

theorem quad_nonneg (u : Cube n) : 0≤quad u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem probe_cont (u : Cube n) : Continuous (probe u) := by unfold probe;fun_prop
theorem quad_cont (n) : Continuous (quad (n:=n)) := by unfold quad;fun_prop

theorem quad_smul (u : Cube n) (s : ℝ) : quad (s • u)=s^2 * quad u := by
  simp only [quad,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem even_quad (x h : Cube n) :
    quad (x+h)+quad (x-h)=2*quad x+2*quad h := by
  simp only [quad,Finset.mul_sum,←Finset.sum_add_distrib,Pi.add_apply,Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pair_diff (u x h : Cube n) : probe u (x+h)-probe u (x-h)=2*probe u h := by
  simp only [probe,Finset.mul_sum,←Finset.sum_sub_distrib,Pi.add_apply,Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pair_scale (u : Cube n) (s : ℝ) : probe u (s • u)=s*quad u := by
  simp only [probe,quad,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem quad_gap (x u : Cube n) (r : ℝ) :
    quad (x-r • u)=quad x-2*r*probe u x+r^2*quad u := by
  simp only [quad,probe,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

def freePrice (u : Cube n) (t a : ℝ) := t^2*quad u/a

theorem optimized (u h : Cube n) (t : ℝ) {a : ℝ} (ha : 0<a) :
    2*t*probe u h-a*quad h ≤ freePrice u t a := by
  have hn := quad_nonneg (h-(t/a) • u)
  rw [quad_gap] at hn
  have he : freePrice u t a-(2*t*probe u h-a*quad h)=
      a*(quad h-2*(t/a)*probe u h+(t/a)^2*quad u) := by
    unfold freePrice
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg ha.le hn)

theorem optimum (u : Cube n) (t : ℝ) {a : ℝ} (ha : 0<a) :
    2*t*probe u ((t/a) • u)-a*quad ((t/a) • u)=freePrice u t a := by
  rw [pair_scale,quad_smul,freePrice]
  field_simp
  ring

theorem wide_eq (x : Cube n) : wide x=Real.exp (-(1/4:ℝ)*quad x) := by
  rw [wide,quad,Finset.mul_sum,Real.exp_sum]
  rfl

end UV.SlabPhoton

end

/-! The logarithm is bounded at each finite volume. Only its
central second difference will have to be uniform in volume.
Every real linear tilt is integrable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ}
structure BoundedLog (V : Cube n → ℝ) : Prop where
  cont : Continuous V
  top : ∃ A : ℝ,∀ x,V x≤A

def Curvature (V : Cube n → ℝ) (δ : ℝ) :=
  ∀ x h, |V (x+h)+V (x-h)-2*V x| ≤ δ*quad h

def exponent (V : Cube n → ℝ) (u : Cube n) (t : ℝ) (x : Cube n) :=
  V x-quad x/2+t*probe u x
def tilt (V : Cube n → ℝ) (u : Cube n) (t : ℝ) (x : Cube n) :=
  Real.exp (exponent V u t x)
def Z (V : Cube n → ℝ) (u : Cube n) (t : ℝ) := ∫ x,tilt V u t x

theorem exponent_pair (V : Cube n → ℝ) (u x h : Cube n) (t : ℝ) :
    exponent V u t (x+h)+exponent V u (-t) (x-h) =
      2*exponent V u 0 x+(V (x+h)+V (x-h)-2*V x)+(2*t*probe u h-quad h) := by
  unfold exponent
  linear_combination -1/2 * even_quad x h + t * pair_diff u x h

variable {V : Cube n → ℝ} (hv : BoundedLog V)
include hv
theorem tilt_light (u : Cube n) (t : ℝ) : Light (tilt V u t) := by
  obtain ⟨A,hA⟩ := hv.top
  refine ⟨((hv.cont.sub ((quad_cont n).div_const _)).add
    (continuous_const.mul (probe_cont u))).rexp,fun _ => Real.exp_pos _,
    Real.exp (A+t^2*quad u),(Real.exp_pos _).le,fun x => ?_⟩
  rw [tilt,exponent,wide_eq,←Real.exp_add,Real.exp_le_exp]
  have h := quad_nonneg (x-(2*t) • u)
  rw [quad_gap] at h
  linarith [hA x]

theorem Z_pos (u : Cube n) (t : ℝ) : 0<Z V u t := by
  have h := tilt_light hv u t
  exact integral_pos_of_integrable_nonneg_nonzero h.cont (light_int h)
    (fun x => (h.pos x).le) (h.pos 0).ne'

omit hv
theorem light_scale {f : Cube n → ℝ} (h : Light f) {c : ℝ} (hc : 0<c) :
    Light (fun x => c*f x) := by
  obtain ⟨A,ha,hA⟩ := h.dom
  exact ⟨continuous_const.mul h.cont,fun _ => mul_pos hc (h.pos _),
    c*A,mul_nonneg hc.le ha,fun x => by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hA x) hc.le⟩

end UV.SlabPhoton

end

/-! The product of opposite source tilts satisfies two sharp
Gaussian bounds. The lower bound uses only a translation and an
integrated arithmetic-geometric mean inequality. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {V : Cube n → ℝ} {δ : ℝ}

theorem weighted_mean {a b c r s : ℝ} (hr : 0<r) (hs : 0<s)
    (ha : 0<a) (hb : 0<b) (hc : c^2≤a*b) :
    2*Real.sqrt (r*s)*c ≤ s*a+r*b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hr.le hs.le)]
  nlinarith [sq_nonneg (s*a-r*b),mul_le_mul_of_nonneg_left hc (mul_pos hr hs).le]

theorem integrated_mean {f g h : Cube n → ℝ} (hf : Light f) (hg : Light g)
    (hh : Light h) (p : Cube n) (he : ∀ x,h x^2≤f (x+p)*g (x-p)) :
    (∫ x,h x)^2 ≤ (∫ x,f x)*(∫ x,g x) := by
  let r := ∫ x,f x
  let s := ∫ x,g x
  have hr : 0<r := integral_pos_of_integrable_nonneg_nonzero hf.cont (light_int hf)
    (fun x => (hf.pos x).le) (hf.pos 0).ne'
  have hs : 0<s := integral_pos_of_integrable_nonneg_nonzero hg.cont (light_int hg)
    (fun x => (hg.pos x).le) (hg.pos 0).ne'
  have hi := (light_int hf).comp_add_right p
  have hj := (light_int hg).comp_sub_right p
  have h₁ := integral_mono ((light_int hh).const_mul (2*Real.sqrt (r*s)))
    ((hi.const_mul s).add (hj.const_mul r))
    (fun x => weighted_mean hr hs (hf.pos _) (hg.pos _) (he x))
  simp only [Pi.add_apply] at h₁
  rw [integral_add (hi.const_mul s) (hj.const_mul r),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_add_right_eq_self,integral_sub_right_eq_self] at h₁
  have h₂ : 2*Real.sqrt (r*s)*(∫ x,h x)≤s*r+r*s := h₁
  have ht := Real.sqrt_pos.mpr (mul_pos hr hs)
  have hu : (∫ x,h x)≤Real.sqrt (r*s) := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith [Real.sq_sqrt (mul_pos hr hs).le]
  exact (pow_le_pow_left₀ (integral_nonneg fun _ => (hh.pos _).le) hu 2).trans_eq
    (Real.sq_sqrt (mul_pos hr hs).le)

variable (hv : BoundedLog V) (hd : Curvature V δ) (u : Cube n) (t : ℝ)
def comparison (V : Cube n → ℝ) (u : Cube n) (t a : ℝ) :=
  Real.exp (freePrice u t a)*Z V u 0 ^2
def twoTilts (V : Cube n → ℝ) (u : Cube n) (t : ℝ) := Z V u t*Z V u (-t)

theorem price_eq (a : ℝ) :
    comparison V u t a=(∫ x,Real.exp (freePrice u t a/2)*tilt V u 0 x)^2 := by
  rw [comparison,integral_const_mul,mul_pow,← Real.exp_nat_mul,Z]
  norm_num
  left
  ring

include hv hd
theorem tilt_upper (hδ : δ<1) : twoTilts V u t≤comparison V u t (1-δ) := by
  rw [price_eq]
  apply midpoint_cube (tilt_light hv u t) (tilt_light hv u (-t))
    (light_scale (tilt_light hv u 0) (Real.exp_pos _))
  intro x y
  let p : Cube n := fun i => (x i-y i)/2
  have hx : midpoint x y+p=x := by ext; simp only [Pi.add_apply,midpoint,p];ring
  have hy : midpoint x y-p=y := by ext; simp only [Pi.sub_apply,midpoint,p];ring
  simp only [tilt,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  have he := exponent_pair V u (midpoint x y) p t
  rw [hx,hy] at he
  have hu := (abs_le.mp (hd (midpoint x y) p)).2
  rw [hx,hy] at hu
  linarith [optimized u p t (sub_pos.mpr hδ)]

theorem tilt_lower (hδ : 0≤δ) : comparison V u t (1+δ)≤twoTilts V u t := by
  rw [price_eq]
  let p := (t/(1+δ)) • u
  apply integrated_mean (tilt_light hv u t) (tilt_light hv u (-t))
    (light_scale (tilt_light hv u 0) (Real.exp_pos _)) p
  intro x
  simp only [tilt,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  have ht : 2*t*probe u p-(1+δ)*quad p=freePrice u t (1+δ) :=
    optimum u t (by positivity)
  linarith [exponent_pair V u x p t,(abs_le.mp (hd x p)).1]

end UV.SlabPhoton

end

/-! Differentiate a real exponential tilt under the integral. The
dominant consists of two fixed tilts of the same density, one in
each direction, and controls every prescribed polynomial order. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {V : Cube n → ℝ} (hv : BoundedLog V) (u : Cube n)
def inserted (V : Cube n → ℝ) (u : Cube n) (j : ℕ) (t : ℝ) (x : Cube n) :=
  (probe u x)^j*tilt V u t x

theorem cost_exp (y : ℝ) (j : ℕ) : |y|^j≤Real.exp (j*|y|) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [Real.add_one_le_exp |y|]) _

theorem tilt_dom (V : Cube n → ℝ) (j : ℕ) {t s : ℝ} (hs : |t|+j≤s) (x : Cube n) :
    ‖inserted V u j t x‖≤tilt V u s x+tilt V u (-s) x := by
  have hp := Real.exp_pos (exponent V u t x)
  rw [inserted,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (show 0<tilt V u t x from hp)]
  apply (mul_le_mul_of_nonneg_right (cost_exp _ _) hp.le).trans
  rw [←Real.exp_add]
  have ht := mul_le_mul_of_nonneg_right hs (abs_nonneg (probe u x))
  have hq := le_abs_self (t*probe u x)
  rw [abs_mul] at hq
  rcases le_total 0 (probe u x) with h|h
  · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonneg h] at ht hq ⊢
    unfold exponent
    linarith
  · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonpos h] at ht hq ⊢
    unfold exponent
    linarith

theorem insert_step (V : Cube n → ℝ) (j : ℕ) (x : Cube n) (t : ℝ) :
    HasDerivAt (fun s => inserted V u j s x) (inserted V u (j+1) t x) t := by
  have he : HasDerivAt (fun s => exponent V u s x) (probe u x) t := by
    simpa only [one_mul,exponent] using
      ((hasDerivAt_id' t).mul_const (probe u x)).const_add (V x-quad x/2)
  convert he.exp.const_mul ((probe u x)^j) using 1
  unfold inserted tilt
  ring

include hv
theorem inserted_cont (j : ℕ) (t : ℝ) : Continuous (inserted V u j t) :=
  ((probe_cont u).pow j).mul (tilt_light hv u t).cont

theorem inserted_int (j : ℕ) (t : ℝ) : Integrable (inserted V u j t) :=
  ((light_int (tilt_light hv u (|t|+j))).add (light_int (tilt_light hv u (-(|t|+j))))).mono'
    (inserted_cont hv u j t).aestronglyMeasurable (ae_of_all _ (tilt_dom u V j le_rfl))

def moment (V : Cube n → ℝ) (u : Cube n) (j : ℕ) (t : ℝ) := ∫ x,inserted V u j t x

theorem moment_step (j : ℕ) (t : ℝ) :
    HasDerivAt (moment V u j) (moment V u (j+1) t) t := by
  let s := |t|+1+((j+1:ℕ):ℝ)
  have hh (r) (hr : r∈Metric.ball t 1) : |r|+((j+1:ℕ):ℝ)≤s := by
    have h := Metric.mem_ball.mp hr
    rw [Real.dist_eq] at h
    unfold s
    linarith [abs_sub_abs_le_abs_sub r t]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=inserted V u j) (F':=inserted V u (j+1)) (μ:=volume) (x₀:=t)
    (bound:=fun x => tilt V u s x+tilt V u (-s) x) zero_lt_one
    (.of_forall fun r => (inserted_cont hv u j r).aestronglyMeasurable)
    (inserted_int hv u j t) (inserted_cont hv u (j+1) t).aestronglyMeasurable
    (ae_of_all _ fun x r hr => tilt_dom u V _ (hh r hr) x)
    ((light_int (tilt_light hv u s)).add (light_int (tilt_light hv u (-s))))
    (ae_of_all _ fun x r _ => insert_step u V j x r)).2

theorem Z_step (t : ℝ) : HasDerivAt (Z V u) (moment V u 1 t) t := by
  have h : moment V u 0=Z V u := by ext; simp [moment,inserted,Z]
  rw [←h]
  exact moment_step hv u 0 t

end UV.SlabPhoton

end

/-! Turn an inequality of two source functions with second-order
contact at zero into an inequality for their second derivatives.
The comparison is non-strict and needs no uniform cubic remainder. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

theorem minimum_slope {F G : ℝ → ℝ} {c : ℝ}
    (h : ∀ t,HasDerivAt F (G t) t) (h' : HasDerivAt G c 0)
    (hz : G 0=0) (hm : ∀ t,F 0≤F t) : 0≤c := by
  by_contra! hn
  have ht := (hasDerivAt_iff_tendsto_slope.mp h').eventually (eventually_lt_nhds hn)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ht)
  obtain ⟨t,ht',he⟩ := exists_hasDerivAt_eq_slope F G hr
    (continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt)).continuousOn (fun x _ => h x)
  have hc := hb (y:=t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht'.1];exact ht'.2)
    (show t∈({0}ᶜ : Set ℝ) from ht'.1.ne')
  rw [slope_def_field,hz,sub_zero,sub_zero] at hc
  have hp : 0≤G t := he.symm ▸ div_nonneg (sub_nonneg.mpr (hm _)) (sub_nonneg.mpr hr.le)
  exact (not_lt.mpr (div_nonneg hp ht'.1.le)) hc

theorem compare_slope {F G U W : ℝ → ℝ} {c d : ℝ}
    (hf : ∀ t,HasDerivAt F (U t) t) (hg : ∀ t,HasDerivAt G (W t) t)
    (hu : HasDerivAt U c 0) (hw : HasDerivAt W d 0)
    (hz : F 0=G 0) (hz' : U 0=W 0) (hm : ∀ t,F t≤G t) : c≤d := by
  apply sub_nonneg.mp
  refine minimum_slope (G:=fun t => W t-U t) (fun t => (hg t).fun_sub (hf t))
    (hw.fun_sub hu) (sub_eq_zero.mpr hz'.symm) (fun t => ?_)
  rw [hz,sub_self]
  exact sub_nonneg.mpr (hm t)

variable {n : ℕ} {V : Cube n → ℝ} (hv : BoundedLog V) (u : Cube n)

def oppositeStep (V : Cube n → ℝ) (u : Cube n) (t : ℝ) :=
  moment V u 1 t*Z V u (-t)+Z V u t*(moment V u 1 (-t)*(-1))
def gaussianStep (V : Cube n → ℝ) (u : Cube n) (a t : ℝ) :=
  Real.exp (freePrice u t a)*(2*t*quad u/a)*Z V u 0^2

theorem price_step (a t : ℝ) :
    HasDerivAt (fun t => freePrice u t a) (2*t*quad u/a) t := by
  simpa only [freePrice,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using
    ((((hasDerivAt_id' t).pow 2).mul_const (quad u)).div_const a)

theorem comparison_step (V : Cube n → ℝ) (a t : ℝ) :
    HasDerivAt (fun t => comparison V u t a) (gaussianStep V u a t) t :=
  (price_step u a t).exp.mul_const _

theorem second_price (V : Cube n → ℝ) (a : ℝ) :
    HasDerivAt (gaussianStep V u a) (2*quad u/a*Z V u 0^2) 0 := by
  have hd := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (quad u)).div_const a)
  convert (((price_step u a 0).exp.fun_mul hd).mul_const (Z V u 0^2)) using 1
  simp [freePrice]

include hv

theorem opposite_step (t : ℝ) : HasDerivAt (twoTilts V u) (oppositeStep V u t) t :=
  (Z_step hv u t).fun_mul ((Z_step hv u (-t)).comp t (hasDerivAt_id' t).neg)

theorem second_tilt : HasDerivAt (oppositeStep V u)
    (2*(moment V u 2 0*Z V u 0-(moment V u 1 0)^2)) 0 := by
  have hm := moment_step hv u 1 0
  have hz := Z_step hv u 0
  have h₁ := (Z_step hv u (-0)).comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have h₂ := (moment_step hv u 1 (-0)).comp 0 (hasDerivAt_id' (0:ℝ)).neg
  convert (hm.fun_mul h₁).fun_add (hz.fun_mul (h₂.mul_const (-1))) using 1
  simp only [Function.comp_apply,neg_zero,Nat.reduceAdd]
  ring

end UV.SlabPhoton

end

/-! The finite-dimensional susceptibility comparison. It applies to
an arbitrary continuous bounded interaction with the stated central
second difference, even when the projected mean is nonzero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {V : Cube n → ℝ} (hv : BoundedLog V) (u : Cube n)
    {δ : ℝ} (hd : Curvature V δ)

def connected (V : Cube n → ℝ) (u : Cube n) :=
  moment V u 2 0/Z V u 0-(moment V u 1 0/Z V u 0)^2

theorem compare_zero (V : Cube n → ℝ) (a : ℝ) :
    comparison V u 0 a=twoTilts V u 0 := by simp [comparison,twoTilts,freePrice,sq]

theorem steps_zero (V : Cube n → ℝ) (a : ℝ) :
    gaussianStep V u a 0=oppositeStep V u 0 := by
  simp [gaussianStep,oppositeStep]
  ring

include hv
theorem centered_product :
    2*connected V u*(Z V u 0)^2 =
      2*(moment V u 2 0*Z V u 0-(moment V u 1 0)^2) := by
  have h := (Z_pos hv u 0).ne'
  unfold connected
  field_simp

include hd
theorem comparison_lower (hδ : 0≤δ) : quad u/(1+δ) ≤ connected V u := by
  have hi := compare_slope (comparison_step u V (1+δ)) (opposite_step hv u)
    (second_price u V _) (second_tilt hv u) (compare_zero u V _) (steps_zero u V _)
    (tilt_lower hv hd u · hδ)
  rw [←centered_product hv, mul_div_assoc] at hi
  exact le_of_mul_le_mul_left
    (le_of_mul_le_mul_right hi (sq_pos_of_pos (Z_pos hv u 0))) (by norm_num : (0:ℝ)<2)

theorem comparison_upper (hδ : δ<1) : connected V u ≤ quad u/(1-δ) := by
  have hi := compare_slope (opposite_step hv u) (comparison_step u V (1-δ))
    (second_tilt hv u) (second_price u V _) (compare_zero u V _).symm (steps_zero u V _).symm
    (tilt_upper hv hd u · hδ)
  rw [←centered_product hv, mul_div_assoc] at hi
  exact le_of_mul_le_mul_left
    (le_of_mul_le_mul_right hi (sq_pos_of_pos (Z_pos hv u 0))) (by norm_num : (0:ℝ)<2)

end UV.SlabPhoton

end

/-! The free law in the whitened coordinates, including its exact normalizing constant in every dimension. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open ProbabilityTheory Real
open scoped ENNReal

variable {n : ℕ}
def normal (n : ℕ) : Measure (Cube n) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
instance (n : ℕ) : IsProbabilityMeasure (normal n) := by unfold normal; infer_instance

def amplitude (n : ℕ) := (Real.sqrt (2*Real.pi))⁻¹ ^ n

theorem amplitude_pos (n : ℕ) : 0 < amplitude n := by unfold amplitude; positivity

theorem free_density (n : ℕ) :
    normal n = volume.withDensity
      (fun x => ENNReal.ofReal (amplitude n * Real.exp (-(quad x)/2))) := by
  let f := gaussianPDFReal 0 1
  have h0 : ∀ x, 0 ≤ f x := gaussianPDFReal_nonneg _ _
  have he (x : Cube n) : amplitude n * Real.exp (-(quad x)/2)=∏ i,f (x i) := by
    simp only [f,gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_sum,quad,
      ←Finset.sum_div,Finset.sum_neg_distrib,amplitude]
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [he]
  change (∫⁻ x, ENNReal.ofReal (∏ i,f (x i)) ∂
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  have hi : ∀ i, Integrable f (volume.restrict (s i)) := fun i =>
    (integrable_gaussianPDFReal _ _).restrict
  rw [←ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (f:=fun _ => f) hi)
    (ae_of_all _ (fun _ => Finset.prod_nonneg fun i _ => h0 _)),
    integral_fintype_prod_eq_prod (fun _ => f),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => h0 x))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ h0)

theorem normal_integral (g : Cube n → ℝ) :
    (∫ x,g x ∂normal n)=amplitude n * ∫ x,g x*Real.exp (-(quad x)/2) := by
  have hc : Continuous (fun x : Cube n => amplitude n * Real.exp (-(quad x)/2)) :=
    continuous_const.mul (((quad_cont n).neg.div_const _).rexp)
  rw [free_density,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),←integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (amplitude_pos n).le (Real.exp_pos _).le),smul_eq_mul]
  ring

end UV.SlabPhoton

end

/-! Connected moments of the tilted probability. Under pullback only the finite Gaussian marginal is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def testMoment (W Y : Ω → ℝ) (j : ℕ) := ∫ x, Y x^j*W x ∂μ

def variance (W Y : Ω → ℝ) :=
  testMoment μ W Y 2/testMoment μ W Y 0 - (testMoment μ W Y 1/testMoment μ W Y 0)^2

theorem test_at_zero (W Y : Ω → ℝ) : testMoment μ W Y 0=∫ x,W x ∂μ := by simp [testMoment]

variable {μ} {V : Cube n → ℝ} {X : Ω → Cube n} (h : MeasurePreserving X μ (normal n))
    (hv : BoundedLog V) (u : Cube n)

include h hv
theorem projected_moment (j : ℕ) :
    testMoment μ (fun z => Real.exp (V (X z))) (fun z => probe u (X z)) j =
      amplitude n * moment V u j 0 := by
  let f := fun x => (probe u x)^j*Real.exp (V x)
  have hf : Continuous f := ((probe_cont u).pow _).mul hv.cont.rexp
  change (∫ z,f (X z) ∂μ)=_
  rw [←integral_map h.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ:=μ.map X)),h.map_eq,normal_integral]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [f,inserted,tilt,exponent,zero_mul,add_zero,mul_assoc,← Real.exp_add,
    sub_eq_add_neg,neg_div]

theorem projected_variance :
    variance μ (fun z => Real.exp (V (X z))) (fun z => probe u (X z)) = connected V u := by
  have he : moment V u 0 0 = Z V u 0 := by simp [moment,inserted,Z]
  simp only [variance,projected_moment h hv,he,connected,
    mul_div_mul_left _ _ (amplitude_pos n).ne']

theorem projected_comparison {δ : ℝ} (hc : Curvature V δ) (hδ : 0≤δ) :
    let z := variance μ (fun z => Real.exp (V (X z))) (fun z => probe u (X z))
    quad u/(1+δ)≤z ∧ (δ<1 → z≤quad u/(1-δ)) := by
  rw [projected_variance h hv]
  exact ⟨comparison_lower hv u hc hδ,comparison_upper hv u hc⟩

end UV.SlabPhoton

end

/-! Pullback to an arbitrary finite set of independent modes. Coordinates with a vanishing projected interaction also stay in the probability measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open ProbabilityTheory
variable {I : Type} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def white (I : Type) : Measure (I → ℝ) := Measure.infinitePi (fun _ : I => gaussianReal 0 1)

instance (I : Type) : IsProbabilityMeasure (white I) := by unfold white; infer_instance

def iid (I : Type) [Fintype I] : Measure (I → ℝ) := Measure.pi (fun _ : I => gaussianReal 0 1)

theorem restriction (s : Finset I) : MeasurePreserving s.restrict (white I) (iid s) :=
  ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict _⟩

variable [Fintype I]

def relabel {J : Type} (e : I ≃ J) (x : I → ℝ) : J → ℝ := fun j => x (e.symm j)

theorem relabel_preserving {J : Type} [Fintype J] (e : I ≃ J) :
    MeasurePreserving (relabel e) (iid I) (iid J) := by
  have h := measurePreserving_piCongrLeft (fun _ : J => gaussianReal 0 1) e
  have he : relabel e = ⇑(MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e) := by
    funext x j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [relabel,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  rw [he]
  exact h

def pairing (u x : I → ℝ) := ∑ i,u i*x i
def power (u : I → ℝ) := ∑ i,u i^2

def Between (δ M v : ℝ) := M/(1+δ)≤v ∧ (δ<1 → v≤M/(1-δ))

theorem finite_comparison {X : Ω → I → ℝ} (hx : MeasurePreserving X μ (iid I))
    {V : (I → ℝ) → ℝ} (hc : Continuous V) (hb : ∃ C : ℝ,∀ x,V x≤C)
    {δ : ℝ} (hd : 0≤δ)
    (hv : ∀ x h, |V (x+h)+V (x-h)-2*V x|≤δ*power h) (u : I → ℝ) :
    Between δ (power u) (variance μ (fun z => Real.exp (V (X z))) (fun z => pairing u (X z))) := by
  let e := Fintype.equivFin I
  let T := relabel e.symm
  have ht : Continuous T := continuous_pi fun i => continuous_apply _
  have he (x : I → ℝ) : T (relabel e x)=x := by ext i; simp [T,relabel]
  have hr (x : Cube (Fintype.card I)) : power (T x)=quad x :=
    e.sum_comp (fun i => x i ^ 2)
  have h : BoundedLog (V ∘ T) :=
    ⟨hc.comp ht,hb.imp fun _ h x => h (T x)⟩
  have hq : Curvature (V ∘ T) δ := fun x y => by
    rw [←hr]
    exact hv (T x) (T y)
  have ha := projected_comparison ((relabel_preserving e).comp hx) h (relabel e u) hq hd
  have hu : quad (relabel e u)=power u := by rw [←hr,he]
  have hp (x : I → ℝ) : probe (relabel e u) (relabel e x) = pairing u x :=
    e.symm.sum_comp (fun i => u i*x i)
  simpa only [Between,Function.comp_apply,he,hu,hp] using ha

end UV.SlabPhoton

end

/-! Removing the projections for a fixed physical test. No assumption on the one-point function. The normalization and both moments are taken through the same limit. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : Type*} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot]

omit [l.IsCountablyGenerated] in
theorem between_limit {δ : ℝ} {M v : α → ℝ} {b c : ℝ}
    (hb : Tendsto M l (𝓝 b)) (hc : Tendsto v l (𝓝 c))
    (h : ∀ᶠ i in l,Between δ (M i) (v i)) : Between δ b c :=
  ⟨le_of_tendsto_of_tendsto (hb.div_const _) hc (h.mono fun _ hi => hi.1),
    fun hd => le_of_tendsto_of_tendsto hc (hb.div_const _) (h.mono fun _ hi => hi.2 hd)⟩

omit [IsProbabilityMeasure μ] [l.NeBot] in
theorem weight_limit {W : α → Ω → ℝ} {w Y : Ω → ℝ}
    (hy : ∀ j : ℕ,j≤2 → Integrable (fun x => Y x^j) μ)
    {C : ℝ} (hw : ∀ i,AEStronglyMeasurable (W i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖W i x‖≤C) (hp : (∫ x,w x ∂μ)≠0)
    (he : ∀ᵐ x ∂μ,Tendsto (fun i => W i x) l (𝓝 (w x))) :
    Tendsto (fun i => variance μ (W i) Y) l (𝓝 (variance μ w Y)) := by
  have h (j : ℕ) (hj : j≤2) :
      Tendsto (fun i => testMoment μ (W i) Y j) l (𝓝 (testMoment μ w Y j)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖Y x ^ j‖*C)
      (Eventually.of_forall fun i => (hy j hj).aestronglyMeasurable.mul (hw i))
      _ ((hy j hj).norm.mul_const C)
    · exact he.mono fun x hx => tendsto_const_nhds.mul hx
    exact Eventually.of_forall fun i => (hb i).mono fun x hx =>
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hz : testMoment μ w Y 0≠0 := by rwa [test_at_zero]
  exact ((h 2 le_rfl).div (h 0 (by decide)) hz).sub
    (((h 1 (by decide)).div (h 0 (by decide)) hz).pow 2)

theorem normed_weight {w : Ω → ℝ} (hi : Integrable w μ) (hp : ∀ᵐ x ∂μ, 1 ≤ w x) :
    (∫ x,w x ∂μ) ≠ 0 := by
  have h := integral_mono_ae (integrable_const 1) hi hp
  exact ne_of_gt ((show (0:ℝ)<∫ _ : Ω,(1:ℝ) ∂μ by simp).trans_le h)

end UV.SlabPhoton

end

/-! A finite test of the untruncated Gaussian sample. Any injection of the observed real mode slots is allowed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open ProbabilityTheory
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {I J : Type}

theorem coordinates [Fintype J] (e : J → I) (he : Function.Injective e) :
    MeasurePreserving (fun x : I → ℝ => fun j => x (e j)) (white I) (iid J) := by
  classical
  let s := Finset.univ.image e
  let f : J → s := fun j => ⟨e j,Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
  let b := Equiv.ofBijective f (show Function.Bijective f by
    refine ⟨fun j k h => he (congrArg Subtype.val h),?_⟩
    rintro ⟨i,hi⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨j,rfl⟩)
  exact (relabel_preserving b.symm).comp (restriction s)

def cylinder (s : Finset I) (u : I → ℝ) (x : I → ℝ) := ∑ i∈s,u i*x i
def cost (s : Finset I) (u : I → ℝ) := ∑ i∈s,u i^2

theorem cylinder_restrict (s : Finset I) (u x : I → ℝ) :
    cylinder s u x=pairing (s.restrict u) (s.restrict x) :=
  (Finset.sum_attach s (fun i => u i*x i)).symm

theorem power_restrict (s : Finset I) (u : I → ℝ) : power (s.restrict u)=cost s u :=
  Finset.sum_attach s (fun i => u i^2)

variable {X : Ω → I → ℝ} (hx : MeasurePreserving X μ (white I))
include hx
theorem slot_lp (i : I) : MemLp (fun x => X x i) 2 μ := by
  have hi : MeasurePreserving (fun x => X x i) μ (gaussianReal 0 1) :=
    (measurePreserving_eval_infinitePi (μ:=fun _ : I => gaussianReal 0 1) i).comp hx
  exact (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving hi

theorem cylinder_lp (s : Finset I) (u : I → ℝ) : MemLp (fun x => cylinder s u (X x)) 2 μ := by
  unfold cylinder
  exact memLp_finset_sum _ (fun i _ => (slot_lp hx i).const_mul _)

theorem slot_mean (i : I) : (∫ x,X x i ∂μ)=0 := by
  have hi : MeasurePreserving (fun x => X x i) μ (gaussianReal 0 1) :=
    (measurePreserving_eval_infinitePi (μ:=fun _ : I => gaussianReal 0 1) i).comp hx
  have h := integral_id_gaussianReal (μ:=0) (v:=1)
  rw [←hi.map_eq,integral_map hi.measurable.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable] at h
  exact h

variable [IsProbabilityMeasure μ]

theorem cylinder_centered (s : Finset I) (u : I → ℝ) : (∫ x,cylinder s u (X x) ∂μ)=0 := by
  unfold cylinder
  rw [integral_finset_sum _ (fun i _ => ((slot_lp hx i).integrable (by norm_num)).const_mul _)]
  simp [integral_const_mul,slot_mean hx]

theorem energy_cylinder (s : Finset I) (u : I → ℝ) :
    (∫ x,cylinder s u (X x)^2 ∂μ) = cost s u := by
  have hv := finite_comparison ((restriction s).comp hx) (V:=fun _ => 0)
    continuous_const ⟨0,fun _ => le_rfl⟩ (le_refl 0)
    (fun x h => by simp) (s.restrict u)
  have he (x : Ω) : pairing (s.restrict u) (s.restrict (X x))=cylinder s u (X x) :=
    (cylinder_restrict ..).symm
  simp only [Function.comp_apply,he,Between,power_restrict,variance,testMoment,
    Real.exp_zero,mul_one,pow_zero,pow_one,cylinder_centered hx,integral_const,
    measureReal_univ_eq_one,one_smul,div_one,zero_pow (by decide : 2 ≠ 0),sub_zero,
    add_zero] at hv
  exact le_antisymm (hv.2 zero_lt_one) hv.1

end UV.SlabPhoton

end

/-! The full isonormal linear probe. Square summability of the free covariance coefficients suffices for convergence in mean square. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {I : Type} {X : Ω → I → ℝ} (hx : MeasurePreserving X μ (white I))
  (u : I → ℝ)
open scoped RealInnerProductSpace

def summand (i : I) : Lp ℝ 2 μ :=
  ((slot_lp hx i).const_mul (u i)).toLp (fun x => u i*X x i)

def isonormal : Lp ℝ 2 μ := ∑' i,summand hx u i

omit [IsProbabilityMeasure μ] in
theorem partial_ae (s : Finset I) :
    (⇑(∑ i∈s,summand hx u i)) =ᵐ[μ] fun x => cylinder s u (X x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [cylinder] using (Lp.coeFn_zero ℝ 2 μ)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have he : (summand hx u i : Ω → ℝ) =ᵐ[μ] fun x => u i*X x i :=
      MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_add (summand hx u i) (∑ j∈s,summand hx u j),he,ih] with x h₁ h₂ h₃
    rw [h₁,Pi.add_apply,h₂,h₃,cylinder,cylinder,Finset.sum_insert hi]

theorem partial_sq (s : Finset I) : ‖∑ i∈s,summand hx u i‖^2=cost s u := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def,←energy_cylinder hx]
  apply integral_congr_ae
  filter_upwards [partial_ae hx u s] with x h
  rw [h,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem summand_summable (hu : Summable (fun i => u i^2)) : Summable (summand hx u) := by
  rw [summable_iff_vanishing_norm]
  intro ε he
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hu (ε^2) (by positivity)
  refine ⟨s,fun t ht => ?_⟩
  have hh := (le_abs_self _).trans_lt (hs t ht)
  exact lt_of_pow_lt_pow_left₀ 2 he.le ((partial_sq hx u t).trans_lt hh)

theorem isonormal_sq (hu : Summable (fun i => u i^2)) :
    ‖isonormal hx u‖^2 = ∑' i,u i^2 :=
  tendsto_nhds_unique (((summand_summable hx u hu).hasSum.norm.pow 2).congr
    (partial_sq hx u)) hu.hasSum

end UV.SlabPhoton

end

/-! Continuity of the connected covariance in the free L² norm for bounded weights. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open scoped RealInnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → ℝ} {C : ℝ} (hw : AEStronglyMeasurable W μ)
    (hb : ∀ᵐ x ∂μ, ‖W x‖≤C)

omit [IsProbabilityMeasure μ] in
theorem variance_ae (W : Ω → ℝ) {Y Z : Ω → ℝ} (h : Y=ᵐ[μ] Z) :
    variance μ W Y=variance μ W Z := by
  have he (j : ℕ) : testMoment μ W Y j=testMoment μ W Z j :=
    integral_congr_ae (h.mono fun _ hh => by simp only [hh])
  simp only [variance,he]

include hw hb
omit [IsProbabilityMeasure μ] in
theorem multiply_lp (Y : Lp ℝ 2 μ) : MemLp (fun x => W x*Y x) 2 μ := by
  apply MemLp.of_le_mul (c:=C) (Lp.memLp Y) (hw.mul (Lp.aestronglyMeasurable _))
  exact hb.mono fun x hx => (norm_mul ..).le.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

def multiply (Y : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (multiply_lp hw hb Y).toLp (fun x => W x*Y x)

omit [IsProbabilityMeasure μ] in
theorem multiply_ae (Y : Lp ℝ 2 μ) :
    (multiply hw hb Y : Ω → ℝ) =ᵐ[μ] (fun x => W x*Y x) :=
  (multiply_lp hw hb Y).coeFn_toLp

omit [IsProbabilityMeasure μ] in
theorem multiply_cont : Continuous (multiply hw hb) := by
  refine (LipschitzWith.of_dist_le_mul (K:=⟨max C 0,le_max_right _ _⟩) (f:=multiply hw hb) ?_).continuous
  intro X Y
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hb,multiply_ae hw hb X,multiply_ae hw hb Y,
    Lp.coeFn_sub (multiply hw hb X) (multiply hw hb Y),Lp.coeFn_sub X Y] with x h h₁ h₂ h₃ h₄
  rw [h₃,h₄,Pi.sub_apply,Pi.sub_apply,h₁,h₂,←mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (norm_nonneg _)

theorem variance_cont : Continuous (fun Y : Lp ℝ 2 μ => variance μ W Y) := by
  let U := (MemLp.of_bound (p:=2) hw C hb).toLp W
  have he (Y : Lp ℝ 2 μ) :
      variance μ W Y = ⟪Y,multiply hw hb Y⟫/(∫ x,W x ∂μ) -
        (⟪Y,U⟫/(∫ x,W x ∂μ))^2 := by
    have h₁ : testMoment μ W Y 1=⟪Y,U⟫ := by
      rw [L2.inner_def,testMoment]
      apply integral_congr_ae
      filter_upwards [(MemLp.of_bound (p:=2) hw C hb).coeFn_toLp] with x h
      simp [U,h,RCLike.inner_apply,mul_comm]
    have h₂ : testMoment μ W Y 2=⟪Y,multiply hw hb Y⟫ := by
      rw [L2.inner_def,testMoment]
      apply integral_congr_ae
      filter_upwards [multiply_ae hw hb Y] with x h
      simp [h,RCLike.inner_apply]
      ring
    rw [variance,h₁,h₂,test_at_zero]
  simp_rw [he]
  exact ((continuous_id.inner (𝕜:=ℝ) (multiply_cont hw hb)).div_const _).sub
    (((continuous_id.inner (𝕜:=ℝ) continuous_const).div_const _).pow 2)

end UV.SlabPhoton

end

/-! Extension of a uniform covariance estimate on cylinder tests to all linear probes of finite free covariance. The weight stays fixed in the L² extension. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : Type} {X : Ω → I → ℝ} (hx : MeasurePreserving X μ (white I))
    {W : Ω → ℝ} {C δ : ℝ} (hw : AEStronglyMeasurable W μ)
    (hb : ∀ᵐ x ∂μ, ‖W x‖≤C)

include hw hb in
theorem comparison_closure {u : I → ℝ} (hu : Summable (fun i => u i^2))
    (h : ∀ s, Between δ (cost s u) (variance μ W (fun x => cylinder s u (X x)))) :
    Between δ (∑' i,u i^2) (variance μ W (isonormal hx u)) := by
  apply between_limit hu.hasSum
    (((variance_cont hw hb).tendsto (isonormal hx u)).comp (summand_summable hx u hu).hasSum)
  refine Eventually.of_forall fun s => ?_
  change Between δ (cost s u) (variance μ W (∑ i∈s,summand hx u i : Lp ℝ 2 μ))
  rw [variance_ae W (partial_ae hx u s)]
  exact h s

theorem moments_le_two {Y : Ω → ℝ} (h : MemLp Y 2 μ) :
    ∀ j : ℕ, j≤2 → Integrable (fun x => Y x^j) μ := by
  intro j hj
  interval_cases j
  · simp
  · simpa using h.integrable (by norm_num)
  simp_rw [sq]
  exact h.integrable_mul h

variable {α : Type*} {l : Filter α} [l.NeBot] [l.IsCountablyGenerated]

include hx in
theorem cut_test {W' : α → Ω → ℝ} (h' : ∀ i,AEStronglyMeasurable (W' i) μ)
    (b' : ∀ i, ∀ᵐ x ∂μ, ‖W' i x‖≤C)
    (hp : (∫ x,W x ∂μ) ≠ 0)
    (he : ∀ᵐ x ∂μ,Tendsto (fun i => W' i x) l (𝓝 (W x)))
    (s : Finset I) (u : I → ℝ)
    (h : ∀ᶠ i in l, Between δ (cost s u) (variance μ (W' i) (fun x => cylinder s u (X x)))) :
    Between δ (cost s u) (variance μ W (fun x => cylinder s u (X x))) :=
  between_limit tendsto_const_nhds
    (weight_limit (moments_le_two (cylinder_lp hx s u)) h' b' hp he) h

end UV.SlabPhoton

end

/-! The real part of the normalized pencil of a skew kernel is exactly the free square norm. We also need the perturbed coercivity constant one half. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

abbrev Mat (I : Type) := Matrix I I ℂ
variable {I : Type} [Fintype I]

def norm2 (x : I → ℂ) := ∑ i,‖x i‖^2

def form (A : Mat I) (x : I → ℂ) := ∑ i, (conj (x i) * (A *ᵥ x) i).re

def Skew (A : Mat I) := ∀ i j,conj (A j i) = -A i j

def Firm (A : Mat I) := ∀ x,norm2 x ≤ 2*form A x

theorem norm2_nonneg (x : I → ℂ) : 0≤norm2 x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem form_add (A B : Mat I) (x : I → ℂ) : form (A+B) x=form A x+form B x := by
  simp [form,add_mulVec,mul_add,Finset.sum_add_distrib]

theorem form_smul (A : Mat I) (t : ℝ) (x : I → ℂ) :
    form ((t:ℂ) • A) x=t*form A x := by
  simp only [form,smul_mulVec,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm,Complex.re_ofReal_mul]

theorem form_expansion (A : Mat I) (x : I → ℂ) :
    form A x=∑ i,∑ j,(conj (x i)* (A i j * x j)).re := by
  simp only [form,mulVec,dotProduct,Finset.mul_sum,Complex.re_sum]

theorem form_skew {A : Mat I} (h : Skew A) (x : I → ℂ) : form A x=0 := by
  have he : form A x= -form A x := by
    rw [form_expansion]
    conv_lhs => rw [Finset.sum_comm]
    rw [←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [←Complex.conj_re (conj (x j)*_),map_mul,map_mul,h i j,starRingEnd_self_apply]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.neg_re,Complex.neg_im]
    ring
  linarith

variable [DecidableEq I]

theorem form_one (x : I → ℂ) : form 1 x=norm2 x := by
  simp only [form,one_mulVec,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,norm2]

theorem skew_pencil {A : Mat I} (h : Skew A) (t : ℝ) (x : I → ℂ) :
    form (compressedPencil A t) x=norm2 x := by
  rw [compressedPencil,form_add,form_one,form_smul,form_skew h,mul_zero,add_zero]

theorem pencil_firm {A : Mat I} (h : Skew A) (t : ℝ) :
    Firm (compressedPencil A t) := by
  intro x
  rw [skew_pencil h]
  linarith [norm2_nonneg x]

theorem firm_unit {A : Mat I} (h : Firm A) : IsUnit A := by
  rw [←mulVec_injective_iff_isUnit]
  intro x y hxy
  have ha := h (x-y)
  simp only [form,mulVec_sub,hxy,sub_self,Pi.zero_apply,mul_zero,Complex.zero_re,
    Finset.sum_const_zero] at ha
  funext i
  apply sub_eq_zero.mp
  have hh : ‖(x-y) i‖^2 ≤ norm2 (x-y) :=
    Finset.single_le_sum (f:=fun j => ‖(x-y) j‖^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hn := norm_nonneg ((x-y) i)
  exact norm_eq_zero.mp (by change ‖(x-y) i‖=0; nlinarith)

end UV.SlabPhoton.FiniteHop

end

/-! The actual determinant derivative along the radial coupling. Factoring at the current matrix avoids choosing a complex logarithm across a cut. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

open Polynomial
open scoped Polynomial Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]
def radial (A : Mat I) (t : ℝ) := Real.log ‖(compressedPencil A t).det‖

def inverseAt (A : Mat I) (t : ℝ) := Ring.inverse (compressedPencil A t)

theorem origin (A : Mat I) : HasDerivAt (radial A) (A.trace.re) 0 := by
  let P := (1+(X : ℂ[X]) • A.map C).det
  have hp : ∀ z, P.eval z = (1+z • A).det := by
    intro z
    simp [P,eval_det,←smul_eq_mul_diagonal]
  have hd := P.hasDerivAt (0:ℂ)
  rw [show P.derivative.eval 0 = _ from Matrix.derivative_det_one_add_X_smul A] at hd
  have hf : HasDerivAt (fun z : ℂ => (1+z • A).det) A.trace 0 := by
    simpa only [←hp] using hd
  have hz := hf.clog (by simp)
  simpa [Complex.log_re,radial,compressedPencil] using hz.real_of_complex

theorem radial_deriv {A : Mat I} (h : Skew A) (t : ℝ) :
    HasDerivAt (radial A) (inverseAt A t*A).trace.re t := by
  let U := compressedPencil A t
  let B := inverseAt A t*A
  have hu : IsUnit U := firm_unit (pencil_firm h t)
  have hmul : U*B=A := by
    change U*(Ring.inverse U*A) = _
    rw [←mul_assoc,Ring.mul_inverse_cancel U hu,one_mul]
  have he (s : ℝ) : compressedPencil A s=U*compressedPencil B (s-t) := by
    change _ = U*(1+((s-t:ℝ):ℂ) • B)
    rw [mul_add,mul_one,Matrix.mul_smul,hmul,Complex.ofReal_sub,sub_smul]
    unfold U compressedPencil
    abel
  have hx : U.det≠0 := isUnit_iff_ne_zero.mp (isUnit_iff_isUnit_det U |>.mp hu)
  have hn (s : ℝ) : (compressedPencil B (s-t)).det ≠ 0 := by
    have hi := firm_unit (pencil_firm h s)
    rw [he,isUnit_iff_isUnit_det,det_mul,isUnit_iff_ne_zero,mul_ne_zero_iff] at hi
    exact hi.2
  have heq : radial A = fun s => Real.log ‖U.det‖ + radial B (s-t) := by
    funext s
    rw [radial,he,det_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx)
      (norm_ne_zero_iff.mpr (hn _))]
    rfl
  rw [heq]
  have hd : HasDerivAt (radial B) B.trace.re (t-t) := by simpa using origin B
  exact (hd.comp_sub_const _ _).const_add _

end UV.SlabPhoton.FiniteHop

end

/-! A two-sided estimate on the integral part of the inverse. The two exterior rows supply the quadrature weights, even when a weight vanishes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I]

theorem dot_bound (x y : I → ℂ) : ‖x ⬝ᵥ y‖^2 ≤ norm2 x*norm2 y := by
  unfold dotProduct
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem firm_bound {A : Mat I} (h : Firm A) (x : I → ℂ) :
    norm2 x ≤ 4*norm2 (A *ᵥ x) := by
  have hf : form A x ≤ ‖(fun i => conj (x i)) ⬝ᵥ (A *ᵥ x)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [dotProduct,Complex.re_sum]
    exact le_rfl
  have h1 : (norm2 x)^2 ≤ (2*‖(fun i => conj (x i)) ⬝ᵥ (A *ᵥ x)‖)^2 :=
    pow_le_pow_left₀ (norm2_nonneg _) ((h x).trans
      (mul_le_mul_of_nonneg_left hf (by norm_num))) 2
  have h2 := dot_bound (fun i => conj (x i)) (A *ᵥ x)
  have he : norm2 (fun i => conj (x i))=norm2 x := by simp [norm2]
  rw [he] at h2
  rcases (norm2_nonneg x).eq_or_lt with hz|hp
  · rw [←hz]; exact mul_nonneg (by norm_num) (norm2_nonneg _)
  apply le_of_mul_le_mul_left _ hp
  nlinarith

variable [DecidableEq I]
theorem middle {A B : Mat I} (h : Firm A) (he : A*B=1) (L R : Mat I) (i j : I) :
    ‖(L*(B*R)) i j‖^2 ≤ 4*norm2 (L i)*norm2 (fun k => R k j) := by
  let v := fun k => R k j
  have hb := firm_bound h (B *ᵥ v)
  rw [mulVec_mulVec,he,one_mulVec] at hb
  have hh := dot_bound (L i) (B *ᵥ v)
  change ‖(L i) ⬝ᵥ (B *ᵥ v)‖^2 ≤ 4*norm2 (L i)*norm2 v
  apply hh.trans
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (norm2_nonneg _)

theorem split_inverse {A B : Mat I} (he : (1+A)*B=1) (he' : B*(1+A)=1) :
    B-1 = -A+A*(B*A) := by
  rw [add_mul,one_mul] at he
  rw [mul_add,mul_one] at he'
  rw [show B*A=1-B from eq_sub_of_add_eq' he',mul_sub,mul_one]
  rw [show A*B=1-B from eq_sub_of_add_eq' he]
  abel

end UV.SlabPhoton.FiniteHop

end

/-! A scalar kernel on positive cubature weights. Distance is allowed to vanish between different spin states or congruent points. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type}

structure Mesh (I : Type) where
  r : I → ℝ
  d : I → I → ℝ
  r0 : ∀ i,0≤r i
  d0 : ∀ i j,0≤d i j
  diag : ∀ i,d i i=0
  symm : ∀ i j,d i j=d j i
  triangle : ∀ i j k,d i k≤d i j+d j k

variable (M : Mesh I)

def decay (s : ℝ) (i j : I) := Real.exp (-s*M.d i j)
def shell (s : ℝ) : Matrix I I ℝ := Matrix.of fun i j => M.r i*M.r j*decay M s i j
def Row [Fintype I] (s K : ℝ) := ∀ i, (∑ j, M.r j^2*decay M s i j)≤K

theorem decay_pos (s : ℝ) (i j : I) : 0<decay M s i j := Real.exp_pos _
theorem decay_symm (s : ℝ) (i j : I) : decay M s j i=decay M s i j := by rw [decay,decay,M.symm j i]

theorem decay_anti {s t : ℝ} (hst : s≤t) (i j : I) : decay M t i j≤decay M s i j :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst) (M.d0 _ _))

theorem shell_eq (s : ℝ) (i j : I) : shell M s i j=M.r i*M.r j*decay M s i j := rfl
theorem shell_pos (s : ℝ) (i j : I) : 0≤shell M s i j :=
  mul_nonneg (mul_nonneg (M.r0 i) (M.r0 j)) (decay_pos M s i j).le
theorem shell_symm (s : ℝ) (i j : I) : shell M s j i=shell M s i j := by
  rw [shell_eq,shell_eq,decay_symm M s i j,mul_comm (M.r j)]
theorem shell_anti {s t : ℝ} (hst : s≤t) (i j : I) : shell M t i j≤shell M s i j :=
  mul_le_mul_of_nonneg_left (decay_anti M hst i j) (mul_nonneg (M.r0 i) (M.r0 j))

variable [Fintype I]
theorem row_weaken {s t K : ℝ} (hs : Row M s K) (hst : s≤t) : Row M t K :=
  fun i => (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (decay_anti M hst i j) (sq_nonneg _)).trans (hs i)

theorem shell_squared {s K : ℝ} (hs : Row M (s+s) K) (i : I) :
    (∑ j,shell M s i j ^ 2)≤M.r i^2*K := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs i) (sq_nonneg _))
  rw [Finset.mul_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shell_eq,mul_pow,mul_pow,mul_assoc,decay,decay,sq (Real.exp _),←Real.exp_add]
  rw [show -s*M.d i j + -s*M.d i j = -(s+s)*M.d i j by ring]

end UV.SlabPhoton.FiniteHop

end

/-! The scalar Schur estimate acts directly on the real quadratic form. No division by a point mass is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] (M : Mesh I)
    {s K c : ℝ} (hs : Row M s K)

omit [Fintype I] in
theorem two_product (i j : I) (x : I → ℂ) (s : ℝ) :
    2*(‖x i‖*shell M s i j*‖x j‖) ≤
      ‖x i‖^2*(M.r j^2*decay M s i j) + ‖x j‖^2*(M.r i^2*decay M s j i) := by
  rw [shell_eq,decay_symm M s i j]
  nlinarith only [mul_nonneg (sq_nonneg (‖x i‖*M.r j-‖x j‖*M.r i))
    (decay_pos M s i j).le]

include hs
theorem schur (x : I → ℂ) :
    (∑ i,∑ j, ‖x i‖*shell M s i j*‖x j‖) ≤ K*norm2 x := by
  let F (i j : I) := ‖x i‖^2*(M.r j^2*decay M s i j)
  have hf : (∑ i,∑ j,F i j) ≤ K*norm2 x := by
    unfold norm2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold F
    rw [←Finset.mul_sum,mul_comm K]
    exact mul_le_mul_of_nonneg_left (hs i) (sq_nonneg _)
  have H : 2*(∑ i,∑ j, ‖x i‖*shell M s i j*‖x j‖)≤∑ i,∑ j,(F i j+F j i) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => two_product M i j x s
  simp only [Finset.sum_add_distrib] at H
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i j => F j i)] at H
  linarith

theorem form_bound (hc : 0≤c) {B : Mat I} (hb : ∀ i j,‖B i j‖≤c*shell M s i j)
    (x : I → ℂ) : |form B x| ≤ c*K*norm2 x := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (schur M hs x) hc)
  rw [form_expansion]
  simp only [Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hb i j) (norm_nonneg _)) (norm_nonneg _)).trans_eq
      (by ring)

variable [DecidableEq I]
theorem perturb (h0 : 0≤c) {A B : Mat I} (ha : Skew A)
    (hb : ∀ i j,‖(B-A) i j‖ ≤ c*shell M s i j)
    (hc : c*K≤1/2) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Firm (compressedPencil B t) := by
  intro x
  have he : compressedPencil B t=compressedPencil A t+(t:ℂ) • (B-A) := by
    simp only [compressedPencil,smul_sub]
    abel
  have hp := (form_bound M hs h0 hb x).trans (mul_le_mul_of_nonneg_right hc (norm2_nonneg _))
  rw [he,form_add,skew_pencil ha,form_smul]
  have hh : - (1/2*norm2 x) ≤ t*form (B-A) x := by
    rw [←neg_le_neg_iff,←mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) ht.1).trans
      ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hp) |>.trans_eq (neg_neg _).symm
  linarith

end UV.SlabPhoton.FiniteHop

end

/-! Diagonal similarity for both real exponential weights and the periodic unitary gauge at an arbitrary root. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} (p : I → ℂ)
def twist (A : Mat I) : Mat I := Matrix.of (fun i j => Complex.exp (p i-p j)*A i j)

theorem twist_apply (A : Mat I) (i j : I) :
    twist p A i j=Complex.exp (p i-p j)*A i j := rfl
theorem twist_diag (A : Mat I) (i : I) : twist p A i i=A i i := by simp [twist]
theorem twist_norm (A : Mat I) (i j : I) :
    ‖twist p A i j‖=Real.exp ((p i).re-(p j).re)*‖A i j‖ := by
  rw [twist_apply,norm_mul,Complex.norm_exp,Complex.sub_re]
theorem twist_add (A B : Mat I) : twist p (A+B)=twist p A+twist p B := by
  ext i j; simp [twist,mul_add]
theorem twist_sub (A B : Mat I) : twist p (A-B)=twist p A-twist p B := by
  ext i j; simp [twist,mul_sub]
theorem twist_mul [Fintype I] (A B : Mat I) :
    twist p (A*B) = twist p A*twist p B := by
  ext i j
  simp only [twist_apply,mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm,←Complex.exp_add,sub_add_sub_cancel]
theorem twist_one [DecidableEq I] : twist p (1 : Mat I)=1 := by
  ext i j
  by_cases h : i=j
  · subst j; rw [twist_diag]
  simp [twist,one_apply_ne h]

theorem twist_skew {A : Mat I} (h : Skew A) (hp : ∀ i,conj (p i)= -p i) :
    Skew (twist p A) := by
  intro i j
  rw [twist_apply,twist_apply,map_mul,h,←Complex.exp_conj,map_sub,hp,hp,neg_sub_neg,mul_neg]

variable [Fintype I] [DecidableEq I]
omit [Fintype I] in
theorem twist_pencil (A : Mat I) (t : ℝ) :
    twist p (compressedPencil A t)=compressedPencil (twist p A) t := by
  unfold compressedPencil
  rw [twist_add,twist_one]
  congr 1
  ext i j
  simp only [twist_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem left_inverse {A : Mat I} (h : Skew A) (t : ℝ) :
    inverseAt A t*compressedPencil A t=1 :=
  Ring.inverse_mul_cancel _ (firm_unit (pencil_firm h t))

theorem right_inverse {A : Mat I} (h : Skew A) (t : ℝ) :
    compressedPencil A t*inverseAt A t=1 :=
  Ring.mul_inverse_cancel _ (firm_unit (pencil_firm h t))

theorem twist_inverse {A : Mat I} (h : Skew A) (t : ℝ) (ht : Firm (compressedPencil (twist p A) t)) :
    twist p (inverseAt A t)=inverseAt (twist p A) t := by
  have he := congrArg (twist p) (left_inverse h t)
  rw [twist_mul,twist_pencil,twist_one] at he
  change _=Ring.inverse _
  rw [←one_mul (Ring.inverse _),←he,mul_assoc,Ring.mul_inverse_cancel _ (firm_unit ht),mul_one]

theorem root_invariant {A : Mat I} (h : Skew A) (hp : ∀ i,conj (p i)= -p i)
    (t : ℝ) (i : I) :
    (inverseAt (twist p A) t * twist p A) i i=(inverseAt A t*A) i i := by
  rw [←twist_inverse p h t (pencil_firm (twist_skew p h hp) t),←twist_mul,twist_diag]

end UV.SlabPhoton.FiniteHop

end

/-! The magnetic Wilson phase has norm one. Conjugating by a real distance function costs only the small weighted Schur norm of the change. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} (M : Mesh I) {s B : ℝ}
def weight (s : ℝ) (o : I) (i : I) : ℂ := (s*M.d i o : ℝ)
def tiltStep (s : ℝ) (o i j : I) := s*M.d i o-s*M.d j o

theorem weight_gap (hs : 0≤s) (o i j : I) : |tiltStep M s o i j|≤s*M.d i j := by
  unfold tiltStep
  have h₁ := mul_le_mul_of_nonneg_left (M.triangle i j o) hs
  have h₂ := mul_le_mul_of_nonneg_left (M.triangle j i o) hs
  rw [M.symm j i] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem exp_diff {x b : ℝ} (h0 : 0≤b) (hx : |x|≤b) :
    |Real.exp x-1| ≤ b*Real.exp b := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  apply abs_le.mpr
  constructor
  · have h := Real.add_one_le_exp x
    have hi := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr h0) h0
    nlinarith
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    nlinarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) h0,
      mul_le_mul_of_nonneg_right hu (Real.exp_pos x).le]

theorem exp_penny {d s : ℝ} (hd : 0≤d) (hs : 0≤s) (hu : s≤1) :
    s*d*Real.exp (s*d)*Real.exp (-3*d) ≤ s*Real.exp (-1*d) := by
  rw [mul_assoc,←Real.exp_add,show -1*d= -d by ring]
  calc
    _ ≤ s*Real.exp d*Real.exp (s*d+ -3*d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show d≤Real.exp d by linarith [Real.add_one_le_exp d]) hs)
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc,←Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hs

variable (hs : 0≤s) (hu : s≤1) (hB : 0≤B) {A : Mat I}
    (ha : ∀ i j, ‖A i j‖≤B*shell M 3 i j)
include hs hu hB ha
theorem conjugate_cost (o i j : I) :
    ‖(twist (weight M s o) A-A) i j‖≤(s*B)*shell M 1 i j := by
  have h := exp_diff (mul_nonneg hs (M.d0 i j)) (weight_gap M hs o i j)
  have h1 : ‖Complex.exp (weight M s o i-weight M s o j)-1‖≤s*M.d i j*Real.exp (s*M.d i j) := by
    unfold weight
    rw [←Complex.ofReal_sub,←Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact h
  rw [Matrix.sub_apply,twist_apply,←sub_one_mul,norm_mul]
  apply (mul_le_mul h1 (ha i j) (norm_nonneg _) ((norm_nonneg _).trans h1)).trans
  simp only [shell_eq,decay]
  have hh := mul_le_mul_of_nonneg_left (exp_penny (M.d0 i j) hs hu)
    (mul_nonneg hB (mul_nonneg (M.r0 i) (M.r0 j)))
  linarith only [hh]

theorem conjugate_row (o i j : I) :
    ‖twist (weight M s o) A i j‖≤B*shell M 1 i j := by
  rw [twist_norm]
  change Real.exp (tiltStep M s o i j) * ‖A i j‖≤_
  apply (mul_le_mul_of_nonneg_left (ha i j) (Real.exp_pos _).le).trans
  simp only [shell_eq,decay]
  rw [mul_left_comm,mul_left_comm (Real.exp _),←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hB
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (M.r0 i) (M.r0 j))
  exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (weight_gap M hs o i j)).2,M.d0 i j])

end UV.SlabPhoton.FiniteHop

end

/-! An entrywise bound on the non-identity piece of the inverse. The estimate is uniform on the entire radial interval. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] (M : Mesh I) {K B s : ℝ}
    (hK : 0≤K) (hr : Row M 1 K) (hB : 0≤B)
    (hs : 0≤s) (hu : s≤1) (hc : s*B*K≤1/2)

def reserve (B K : ℝ) := B+2*B^2*K
theorem reserve_pos (hB : 0≤B) (hK : 0≤K) : 0≤reserve B K := by unfold reserve;positivity

include hr
theorem row_square {v : I → ℂ} {i : I} (h : ∀ j, ‖v j‖≤B*shell M 1 i j) :
    norm2 v ≤ B^2*(M.r i^2*K) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (shell_squared M (row_weaken M hr (show (1:ℝ)≤1+1 by norm_num)) i) (sq_nonneg B))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (h j) 2).trans_eq (mul_pow ..)

variable [DecidableEq I]
include hK hB

theorem middle_bound {A G : Mat I} (hh : Firm (1+A)) (hg : (1+A)*G=1)
    (hi : G*(1+A)=1) (h : ∀ i j, ‖A i j‖≤B*shell M 1 i j) (i j : I) :
    ‖(G-1) i j‖≤reserve B K * (M.r i*M.r j) := by
  have hi' := row_square M hr (h i)
  have hj' := row_square M hr (i:=j) (v:=fun u => A u j) (fun u =>
    (h u j).trans_eq (by rw [shell_symm M 1 j u]))
  have ha : ‖(A*(G*A)) i j‖ ≤ 2*B^2*K*(M.r i*M.r j) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (mul_nonneg (M.r0 i) (M.r0 j)))
    apply (middle hh hg A A i j).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hi' (by norm_num)) hj'
      (norm2_nonneg _) (by positivity)).trans_eq
    ring
  have hb : ‖A i j‖≤B*(M.r i*M.r j) := by
    apply (h i j).trans
    apply mul_le_mul_of_nonneg_left _ hB
    rw [shell_eq]
    exact mul_le_of_le_one_right (mul_nonneg (M.r0 i) (M.r0 j))
      (Real.exp_le_one_iff.mpr (by nlinarith [M.d0 i j]))
  rw [split_inverse hg hi,Matrix.add_apply,Matrix.neg_apply,reserve,add_mul]
  exact (norm_add_le ..).trans (add_le_add (by rwa [norm_neg]) ha)

include hs hu hc
theorem inverse_bound {A : Mat I} (ha : ∀ i j, ‖A i j‖≤B*shell M 3 i j)
    (h : Skew A) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (i j : I) :
    ‖(inverseAt A t -1) i j‖ ≤ reserve B K * shell M s i j := by
  let p := weight M s j
  let T := twist p A
  let U := (t:ℂ) • T
  let G := inverseAt T t
  have hf : Firm (1+U) := perturb M hr (mul_nonneg hs hB) h
    (conjugate_cost M hs hu hB ha j) hc ht
  have hg : (1+U)*G=1 := Ring.mul_inverse_cancel _ (firm_unit hf)
  have hi : G*(1+U)=1 := Ring.inverse_mul_cancel _ (firm_unit hf)
  have hb (k l : I) : ‖U k l‖≤B*shell M 1 k l := by
    rw [show U=(t:ℂ) • T from rfl,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (conjugate_row M hs hu hB ha j k l)
  have hh : ‖twist p (inverseAt A t-1) i j‖ ≤ reserve B K * (M.r i*M.r j) := by
    rw [twist_sub,twist_one,twist_inverse p h t hf]
    exact middle_bound M hK hr hB hf hg hi hb i j
  rw [twist_norm] at hh
  simp only [p,weight,Complex.ofReal_re,M.diag,mul_zero,sub_zero] at hh
  rw [shell_eq,decay,neg_mul,Real.exp_neg,←mul_assoc,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hh

end UV.SlabPhoton.FiniteHop

end

/-! Resolvent differences before tracing. Both placements of two Wilson variations and the contact difference enter with their exact signs. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]
def response (A : Mat I) (t : ℝ) := inverseAt A t*A

theorem inverse_right {A : Mat I} (h : Skew A) (t : ℝ) :
    inverseAt A t+(t:ℂ) • (inverseAt A t*A)=1 := by
  simpa only [compressedPencil,mul_add,mul_one,Matrix.mul_smul] using left_inverse h t

theorem inverse_left {A : Mat I} (h : Skew A) (t : ℝ) :
    inverseAt A t+(t:ℂ) • (A*inverseAt A t)=1 := by
  simpa only [compressedPencil,add_mul,one_mul,smul_mul_assoc] using right_inverse h t

theorem inverse_diff {A B : Mat I} (h : Skew A) (k : Skew B) (t : ℝ) :
    inverseAt B t - inverseAt A t =
      -(t:ℂ) • (inverseAt A t*(B-A)*inverseAt B t) := by
  have hx : compressedPencil A t - compressedPencil B t = -(t:ℂ) • (B-A) := by
    unfold compressedPencil
    rw [neg_smul,smul_sub]
    abel
  rw [←smul_mul_assoc,←Matrix.mul_smul,←hx,mul_sub,sub_mul,left_inverse h,
    Matrix.mul_assoc,right_inverse k,mul_one,one_mul]

theorem response_diff {A B : Mat I} (h : Skew A) (k : Skew B) (t : ℝ) :
    response B t - response A t = inverseAt A t*(B-A)*inverseAt B t := by
  unfold response
  have he : B*inverseAt B t = inverseAt B t*B := by
    have hx : B*compressedPencil B t=compressedPencil B t*B := by
      simp only [compressedPencil,mul_add,add_mul,mul_one,one_mul,Matrix.mul_smul,smul_mul_assoc]
    calc
      _ = (inverseAt B t*compressedPencil B t)*(B*inverseAt B t) := by rw [left_inverse k,one_mul]
      _ = _ := by rw [←Matrix.mul_assoc,Matrix.mul_assoc _ _ B,←hx,←Matrix.mul_assoc,
        Matrix.mul_assoc,right_inverse k,mul_one]
  have hc := congrArg (fun x : Mat I => x*(inverseAt B t*B)) (inverse_right h t)
  have hd := congrArg (fun x : Mat I => inverseAt A t*A*x) (inverse_right k t)
  dsimp only at hc hd
  rw [add_mul,smul_mul_assoc,one_mul] at hc
  rw [mul_add,Matrix.mul_smul,mul_one] at hd
  rw [mul_sub,sub_mul,Matrix.mul_assoc _ B,he]
  calc
    _ = (inverseAt A t*(inverseAt B t*B)+(t:ℂ) • (inverseAt A t*A*(inverseAt B t*B))) -
        (inverseAt A t*A*inverseAt B t + (t:ℂ) • (inverseAt A t*A*(inverseAt B t*B))) := by
      rw [hc,hd]
    _ = _ := by abel

def double (D J : Mat I) := D*J*D

theorem response_expand {A B : Mat I} (h : Skew A) (k : Skew B) (t : ℝ) :
    response B t - response A t =
      inverseAt A t*((B-A)-(t:ℂ) • double (B-A) (inverseAt B t))*inverseAt A t := by
  have hh := inverse_diff k h t
  rw [show A-B= -(B-A) by abel,mul_neg,neg_mul,smul_neg,neg_smul,neg_neg] at hh
  rw [response_diff h k]
  unfold double
  conv_rhs => rw [mul_sub,sub_mul,Matrix.mul_smul,smul_mul_assoc]
  have hc := congrArg (fun x : Mat I => inverseAt A t*(B-A)*x) hh
  dsimp only at hc
  rw [mul_sub,Matrix.mul_smul] at hc
  simp only [Matrix.mul_assoc] at hc ⊢
  rw [←hc]
  abel

end UV.SlabPhoton.FiniteHop

end

/-! Radial formula with a separate unitary gauge chosen at each rooted diagonal entry. A bound uniform in the radial parameter controls the complete log determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

def gap (A B C : Mat I) (t : ℝ) : Mat I :=
  (response B t-response A t)+(response C t-response A t)

theorem gap_expand {A B C : Mat I} (h : Skew A) (k : Skew B) (l : Skew C) (t : ℝ) :
    gap A B C t = inverseAt A t*(((B-A)+(C-A))-
      ((t:ℂ) • double (B-A) (inverseAt B t)+(t:ℂ) • double (C-A) (inverseAt C t)))*inverseAt A t := by
  rw [gap,response_expand h k,response_expand h l,←add_mul,←mul_add]
  congr 2
  abel

def difference (A B C : Mat I) (t : ℝ) :=
   (radial B t-radial A t)+(radial C t-radial A t)

theorem diff_deriv {A B C : Mat I} (h : Skew A) (k : Skew B) (l : Skew C) (t : ℝ) :
    HasDerivAt (difference A B C) (gap A B C t).trace.re t := by
  simpa only [gap,response,trace_add,trace_sub,Complex.add_re,Complex.sub_re] using
    ((radial_deriv k t).sub (radial_deriv h t)).fun_add ((radial_deriv l t).sub (radial_deriv h t))

theorem gap_twist {A B C : Mat I} (k : Skew B) (l : Skew C)
    (p q : I → ℂ) (hp : ∀ i,conj (p i)= -p i) (hq : ∀ i,conj (q i)= -q i) (t : ℝ) (i : I) :
    gap A (twist p B) (twist q C) t i i=gap A B C t i i := by
  simp only [gap,response,Matrix.add_apply,Matrix.sub_apply,
    root_invariant p k hp,root_invariant q l hq]

theorem reduce_central {A B C : Mat I} (h : Skew A) (k : Skew B) (l : Skew C)
    {f : I → ℝ} (he : ∀ (t : ℝ), t∈Icc (0:ℝ) 1 → ∀ i, ‖gap A B C t i i‖ ≤ f i) :
    |radial B 1+radial C 1-2*radial A 1| ≤ ∑ i,f i := by
  have hh : ‖difference A B C 1 - difference A B C 0‖ ≤ ∑ i,f i := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f':=fun t => (gap A B C t).trace.re)
      (fun t _ => (diff_deriv h k l t).hasDerivWithinAt)
    intro t ht
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum
      fun i _ => he t (Ico_subset_Icc_self ht) i))
  rw [Real.norm_eq_abs,difference,difference,show radial A 0=0 by simp [radial,compressedPencil],
    show radial B 0=0 by simp [radial,compressedPencil],show radial C 0=0 by simp [radial,compressedPencil]] at hh
  convert hh using 2
  ring

end UV.SlabPhoton.FiniteHop

end

/-! Entrywise domination before any integrations. The mixed pair budget includes both orderings, including repetitions on a single edge. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

abbrev Table (I : Type) := Matrix I I ℝ
variable {I : Type} {A B : Mat I} {P Q : Table I}
def Below (A : Mat I) (P : Table I) := ∀ i j, ‖A i j‖≤P i j

theorem Below.nonneg (h : Below A P) (i j : I) : 0≤P i j :=
  (norm_nonneg _).trans (h i j)

theorem Below.add (h : Below A P) (g : Below B Q) : Below (A+B) (P+Q) := by
  intro i j
  rw [Matrix.add_apply,Matrix.add_apply]
  exact (norm_add_le ..).trans (add_le_add (h i j) (g i j))

theorem Below.sub (h : Below A P) (g : Below B Q) : Below (A-B) (P+Q) := by
  intro i j
  rw [Matrix.sub_apply,Matrix.add_apply]
  exact (norm_sub_le ..).trans (add_le_add (h i j) (g i j))

theorem Below.scale (h : Below A P) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Below ((t:ℂ) • A) P := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h i j)

variable [Fintype I]
theorem Below.mul (h : Below A P) (g : Below B Q) : Below (A*B) (P*Q) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply (norm_sum_le ..).trans
  exact Finset.sum_le_sum fun k _ => (norm_mul ..).le.trans
    (mul_le_mul (h i k) (g k j) (norm_nonneg _) (h.nonneg i k))

theorem double_budget {K : Table I} (hk : ∀ i j,0≤K i j) (hq : ∀ i j,0≤Q i j)
    (ha : ∀ i j, ‖A i j‖^2≤K i j*Q i j)
    (hb : Below B P) : Below (double A B) (K*P*Q+Q*P*K) := by
  intro i j
  simp only [double,Matrix.add_apply,Matrix.mul_apply,Finset.sum_mul,←Finset.sum_add_distrib]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun k _ => (norm_sum_le ..).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul,norm_mul]
  have hh : ‖A i l‖*‖A k j‖ ≤ K i l*Q k j + Q i l*K k j := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (hk ..) (hq ..)) (mul_nonneg (hq ..) (hk ..)))
    rw [mul_pow]
    apply (mul_le_mul (ha i l) (ha k j) (sq_nonneg _) (mul_nonneg (hk ..) (hq ..))).trans
    nlinarith only [sq_nonneg (K i l*Q k j),sq_nonneg (Q i l*K k j),
      mul_nonneg (mul_nonneg (hk i l) (hq k j)) (mul_nonneg (hq i l) (hk k j))]
  have hr := mul_le_mul (hb l k) hh (by positivity) (hb.nonneg l k)
  linarith only [hr]

end UV.SlabPhoton.FiniteHop

end

/-! Assemble the three radial matrix estimates under independent gauge corrections on the two varied fields. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

def limitTable (R K Q : Table I) : Table I :=
  R*Q*R+((R*K*R)*Q*R+R*Q*(R*K*R))+((R*K*R)*Q*R+R*Q*(R*K*R))

theorem bound_gap {A B C : Mat I} (ha : Skew A) (hb : Skew B) (hc : Skew C)
    {R K Q : Table I} {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (ia : Below (inverseAt A t) R) (ib : Below (inverseAt B t) R)
    (ic : Below (inverseAt C t) R) (hk : ∀ i j,0≤K i j)
    (h₁ : ∀ i j, ‖(B-A) i j‖^2≤K i j*Q i j)
    (h₂ : ∀ i j, ‖(C-A) i j‖^2≤K i j*Q i j)
    (h₃ : Below ((B-A)+(C-A)) Q) :
    Below (gap A B C t) (limitTable R K Q) := by
  have h₄ := (double_budget hk h₃.nonneg h₁ ib).scale ht
  have h₅ := (double_budget hk h₃.nonneg h₂ ic).scale ht
  have hh := (ia.mul (h₃.sub (h₄.add h₅))).mul ia
  rw [gap_expand ha hb hc]
  convert hh using 1
  simp only [limitTable,mul_add,add_mul,Matrix.mul_assoc,add_assoc]

def resolvent (M : Mesh I) (s b K : ℝ) : Table I := 1 + reserve b K • shell M s

theorem below_R (M : Mesh I) {s b K : ℝ} (hK : 0≤K) (hr : Row M 1 K)
    (hb : 0≤b) (hs : 0≤s) (hu : s≤1) (hc : s*b*K≤1/2)
    {A : Mat I} (ha : ∀ i j, ‖A i j‖≤b*shell M 3 i j)
    (h : Skew A) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Below (inverseAt A t) (resolvent M s b K) := by
  have hh : Below (inverseAt A t-1) (reserve b K • shell M s) :=
    inverse_bound M hK hr hb hs hu hc ha h ht
  have hi : Below (1 : Mat I) 1 := by
    intro i j
    by_cases h : i=j <;> simp [h,one_apply]
  rw [show inverseAt A t=1+(inverseAt A t-1) by abel]
  exact hi.add hh

theorem phase_budget (M : Mesh I) {s b K : ℝ} (hK : 0≤K) (hr : Row M 1 K)
    (hb : 0≤b) (hs : 0≤s) (hu : s≤1) (hc : s*b*K≤1/2)
    {A : Mat I} (ha : ∀ i j, ‖A i j‖≤b*shell M 3 i j) (h : Skew A)
    {p : I → ℂ} (hp : ∀ i,conj (p i)= -p i)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Below (inverseAt (twist p A) t) (resolvent M s b K) := by
  apply below_R M hK hr hb hs hu hc _ (twist_skew p h hp) ht
  have hh (i) : (p i).re=0 := by
    have hv := congrArg Complex.re (hp i)
    rw [Complex.conj_re,Complex.neg_re] at hv
    linarith
  intro i j
  rw [twist_norm,hh,hh,sub_zero,Real.exp_zero,one_mul]
  exact ha i j

end UV.SlabPhoton.FiniteHop

end

/-! Weighted row estimates for nonnegative comparison kernels. Submultiplicativity keeps the same distance exponent through an arbitrary finite product. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] (M : Mesh I) (a : ℝ)
def reach (i j : I) := Real.exp (a*M.d i j)*M.r j

structure Paid (P : Table I) (C : ℝ) : Prop where
  pos : 0≤C
  nn : ∀ i j,0≤P i j
  pay : ∀ i,(∑ j,P i j*reach M a i j)≤C*M.r i

variable {M a} {P Q : Table I} {b c : ℝ}
theorem Paid.add (hp : Paid M a P b) (hq : Paid M a Q c) : Paid M a (P+Q) (b+c) where
  pos := add_nonneg hp.pos hq.pos
  nn i j := add_nonneg (hp.nn i j) (hq.nn i j)
  pay i := by
    simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib]
    exact add_le_add (hp.pay i) (hq.pay i)

theorem Paid.scale (hp : Paid M a P b) (hc : 0≤c) : Paid M a (c • P) (c*b) where
  pos := mul_nonneg hc hp.pos
  nn i j := mul_nonneg hc (hp.nn i j)
  pay i := by
    simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hp.pay i) hc

theorem Paid.mul (hp : Paid M a P b) (hq : Paid M a Q c) (ha : 0≤a) : Paid M a (P*Q) (b*c) where
  pos := mul_nonneg hp.pos hq.pos
  nn i j := Finset.sum_nonneg fun k _ => mul_nonneg (hp.nn i k) (hq.nn k j)
  pay i := by
    have h (k j : I) : reach M a i j ≤ Real.exp (a*M.d i k)*reach M a k j := by
      rw [reach,reach,←mul_assoc,←Real.exp_add,←mul_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (M.triangle i k j) ha)) (M.r0 j)
    simp only [Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm,mul_comm b c,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hp.pay i) hq.pos)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    calc
      _ ≤ ∑ j,P i k*Real.exp (a*M.d i k)*(Q k j*reach M a k j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        apply (mul_le_mul_of_nonneg_left (h k j)
          (mul_nonneg (hp.nn i k) (hq.nn k j))).trans_eq
        ring
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        apply (mul_le_mul_of_nonneg_left (hq.pay k)
          (mul_nonneg (hp.nn i k) (Real.exp_pos _).le)).trans_eq
        unfold reach
        ring

theorem paid_one [DecidableEq I] (M : Mesh I) (a : ℝ) : Paid M a 1 1 where
  pos := zero_le_one
  nn i j := by simp [one_apply]; split <;> norm_num
  pay i := by simp [one_apply,reach,M.diag]

theorem paid_shell {s : ℝ} (hc : 0≤c) (h : Row M (s-a) c) :
    Paid M a (shell M s) c where
  pos := hc
  nn := shell_pos M s
  pay i := by
    rw [mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (h i) (M.r0 i))
    rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    have hh : decay M s i j*Real.exp (a*M.d i j)=decay M (s-a) i j := by
      rw [decay,decay,←Real.exp_add]
      congr 1
      ring
    rw [shell_eq,reach,←hh]
    ring

end UV.SlabPhoton.FiniteHop

end

/-! Average a marked matrix between two charged strings. The direction is always measured in the same volume convention as the kinetic form. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I Y : Type} [Fintype I] [MeasurableSpace Y]
   {ν : Measure Y} {M : Mesh I} {a : ℝ} {o : I} {C : ℝ}
   {P R : Table I} {u v : ℝ} {Q : Y → Table I}
def Mirror (S : Table I) := ∀ i j,S j i=S i j

structure Budget (ν : Measure Y) (M : Mesh I) (a : ℝ) (o : I) (C : ℝ)
    (Q : Y → Table I) : Prop where
  pos : 0≤C
  int : ∀ i j, Integrable (fun y => Q y i j) ν
  price : ∀ i j,(∫ y,Q y i j ∂ν)≤C*reach M a o i*reach M a o j

theorem sandwich_expand (P Q R : Table I) (o : I) :
    (P*Q*R) o o=∑ j,∑ i, (P o i*Q i j)*R j o := by
  simp only [Matrix.mul_apply,Finset.sum_mul]

theorem average (hp : Paid M a P u) (hr : Paid M a R v) (hs : Mirror R)
    (h : Budget ν M a o C Q) :
    Integrable (fun y => (P*Q y*R) o o) ν ∧
    (∫ y,(P*Q y*R) o o ∂ν)≤u*v*C*M.r o^2 := by
  have hi (j i : I) : Integrable (fun y => (P o i*Q y i j)*R j o) ν :=
    ((h.int i j).const_mul _).mul_const _
  have hj (j : I) : Integrable (fun y => ∑ i,(P o i*Q y i j)*R j o) ν :=
    integrable_finset_sum _ fun i _ => hi j i
  simp only [sandwich_expand]
  refine ⟨integrable_finset_sum _ fun j _ => hj j,?_⟩
  rw [integral_finset_sum _ (fun j _ => hj j)]
  have hc : 0≤C := h.pos
  have hr0 : 0≤∑ i,R o i*reach M a o i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hr.nn o i) (mul_nonneg (Real.exp_pos _).le (M.r0 _))
  have hprod := mul_le_mul_of_nonneg_right
    (mul_le_mul (hp.pay o) (hr.pay o) hr0 (mul_nonneg hp.pos (M.r0 _))) hc
  apply le_trans _ (hprod.trans_eq (by ring))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_finset_sum _ (fun i _ => hi j i),Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_mul_const,integral_const_mul,hs o j]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.price i j) (hp.nn o i)) (hr.nn o j)).trans_eq
  ring

def bill (u v : ℝ) := u*u+(v*u+u*v)+(v*u+u*v)

theorem integrated_bound {K : Table I} (hp : Paid M a P u) (hs : Mirror P)
    (hr : Paid M a (P*K*P) v) (hs' : Mirror (P*K*P))
    (h : Budget ν M a o C Q) :
    Integrable (fun y => limitTable P K (Q y) o o) ν ∧
    (∫ y,limitTable P K (Q y) o o ∂ν)≤bill u v*C*M.r o^2 := by
  obtain ⟨h₁,b₁⟩ := average hp hp hs h
  obtain ⟨h₂,b₂⟩ := average hr hp hs h
  obtain ⟨h₃,b₃⟩ := average hp hr hs' h
  simp only [limitTable,Matrix.add_apply]
  refine ⟨(h₁.add (h₂.add h₃)).add (h₂.add h₃),?_⟩
  have hi : Integrable (fun y => (P*K*P*Q y*P) o o + (P*Q y*(P*K*P)) o o) ν := h₂.add h₃
  have hj : Integrable (fun y => (P*Q y*P) o o + ((P*K*P*Q y*P) o o + (P*Q y*(P*K*P)) o o)) ν := h₁.add hi
  rw [integral_add hj hi,integral_add h₁ hi,
    integral_add h₂ h₃]
  unfold bill
  linarith

end UV.SlabPhoton.FiniteHop

end

/-! Uniform constants for the radial argument. The Schur exponent is chosen from the kernel and mass alone. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

structure Rates where
  b : ℝ
  K : ℝ
  s : ℝ
  H : ℝ
  b0 : 0≤b
  K0 : 0≤K
  s0 : 0<s
  s1 : s≤1
  pert : s*b*K ≤ 1/2
  H0 : 0≤H

def scaleRate (b K : ℝ) := (2*(1+b*K))⁻¹
omit [Fintype I] [DecidableEq I] in
theorem exists_rate {b K : ℝ} (hb : 0≤b) (hK : 0≤K) :
    0<scaleRate b K ∧ scaleRate b K≤1 ∧ scaleRate b K*b*K≤1/2 := by
  unfold scaleRate
  refine ⟨by positivity,inv_le_one_of_one_le₀ (by nlinarith),?_⟩
  rw [mul_assoc,mul_comm (2*(1+b*K))⁻¹,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

variable (D : Rates) (M : Mesh I)
def bare := D.b • shell M 3
def dressed := resolvent M D.s D.b D.K
def single := 1+reserve D.b D.K*D.H
def pair := single D*(D.b*D.H)*single D
def rate := bill (single D) (pair D)

omit [Fintype I] [DecidableEq I] in
theorem rate_nonneg : 0≤rate D := by
  have h₁ := reserve_pos D.b0 D.K0
  have h₂ := D.b0
  have h₃ := D.H0
  unfold rate bill pair single
  positivity

omit [DecidableEq I] in
theorem paid_bare (hH : Row M (D.s/2) D.H) :
    Paid M (D.s/2) (bare D M) (D.b*D.H) :=
  (paid_shell D.H0 (row_weaken M hH (show D.s/2 ≤ 3-D.s/2 by linarith [D.s1]))).scale D.b0

theorem paid_dressed (hH : Row M (D.s/2) D.H) :
    Paid M (D.s/2) (dressed D M) (single D) :=
  (paid_one M _).add ((paid_shell D.H0
    (row_weaken M hH (show D.s/2≤D.s-D.s/2 by linarith))).scale
      (reserve_pos D.b0 D.K0))

theorem paid_pair (hH : Row M (D.s/2) D.H) :
    Paid M (D.s/2) (dressed D M*bare D M*dressed D M) (pair D) := by
  have h := paid_dressed D M hH
  have h' := half_pos D.s0
  exact (h.mul (paid_bare D M hH) h'.le).mul h h'.le

omit [Fintype I] in
theorem mirror_dressed : Mirror (dressed D M) := by
  intro i j
  simp only [dressed,resolvent,Matrix.add_apply,Matrix.smul_apply,shell_symm M D.s i j,
    Matrix.one_apply]
  by_cases h : i=j
  · subst j;rfl
  rw [if_neg (Ne.symm h),if_neg h]

theorem mirror_pair : Mirror (dressed D M*bare D M*dressed D M) := by
  let S := dressed D M
  let P := bare D M
  have h : Sᵀ=S := by ext i j;exact mirror_dressed D M i j
  have k : Pᵀ=P := by
    ext i j
    simp only [P,bare,Matrix.transpose_apply,Matrix.smul_apply,shell_symm M 3 i j]
  have he : (S*P*S)ᵀ=S*P*S := by
    rw [transpose_mul,transpose_mul,h,k,Matrix.mul_assoc]
  intro i j
  exact congrArg (fun x : Table I => x i j) he

end UV.SlabPhoton.FiniteHop

end

/-! The finite proof chooses one translate of each cubature. The determinant applies to a single common translate, while conjugations may depend on the root. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {D : Rates} {M : Mesh I}
    {A B C : Mat I}

structure Sized (D : Rates) (M : Mesh I) (A : Mat I) : Prop where
  skew : Skew A
  below : Below A (bare D M)

def pureGauge (p : I → ℂ) := ∀ i, conj (p i)= -p i

def Anchored (D : Rates) (M : Mesh I) (A B C : Mat I) (Q : Table I) :=
  ∃ p : I → ℂ, pureGauge p ∧
    (∀ i j,‖(twist p B-A) i j‖^2≤bare D M i j*Q i j) ∧
    (∀ i j,‖(twist (-p) C-A) i j‖^2≤bare D M i j*Q i j) ∧
    Below ((twist p B-A)+(twist (-p) C-A)) Q

theorem rooted_gap (hK : Row M 1 D.K) (ha : Sized D M A)
    (hb : Sized D M B) (hc : Sized D M C) {Q : Table I}
    (h : Anchored D M A B C Q) (o : I) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ‖gap A B C t o o‖≤limitTable (dressed D M) (bare D M) Q o o := by
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := h
  have hq : pureGauge (-p) := fun i => by rw [Pi.neg_apply,map_neg,hp i]
  have ia := below_R M D.K0 hK D.b0 D.s0.le D.s1 D.pert ha.below ha.skew ht
  have ib := phase_budget M D.K0 hK D.b0 D.s0.le D.s1 D.pert hb.below hb.skew hp ht
  have ic := phase_budget M D.K0 hK D.b0 D.s0.le D.s1 D.pert hc.below hc.skew hq ht
  rw [←gap_twist hb.skew hc.skew p (-p) hp hq]
  exact bound_gap ha.skew (twist_skew p hb.skew hp) (twist_skew (-p) hc.skew hq)
    ht ia ib ic ha.below.nonneg h₁ h₂ h₃ o o

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {L : ℝ} {W : I → Y → Table I}
theorem one_shift (hp : ν ≠ 0) (hH : Row M (D.s/2) D.H)
    (hs : (∑ i,M.r i^2)=4*ν.real univ)
    (hw : ∀ i, Budget ν M (D.s/2) i L (W i)) :
    ∃ y,(∑ i,limitTable (dressed D M) (bare D M) (W i y) i i)≤4*rate D*L := by
  let f (i : I) (y : Y) := limitTable (dressed D M) (bare D M) (W i y) i i
  have h (i : I) : Integrable (f i) ν ∧ (∫ y,f i y ∂ν)≤ rate D*L*M.r i^2 :=
    integrated_bound (paid_dressed D M hH) (mirror_dressed D M)
      (paid_pair D M hH) (mirror_pair D M) (hw i)
  obtain ⟨y,hy⟩ := exists_le_average hp (integrable_finset_sum Finset.univ
    (f:=f) (fun i _ => (h i).1))
  refine ⟨y,hy.trans ?_⟩
  rw [average_eq,smul_eq_mul,integral_finset_sum _ (fun i _ => (h i).1)]
  haveI : NeZero ν := ⟨hp⟩
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (h i).2))
    (inv_nonneg.mpr measureReal_nonneg)).trans_eq
  rw [←Finset.mul_sum,hs]
  have hn : ν.real univ ≠ 0 := measureReal_univ_ne_zero
  field_simp

theorem shift_estimate (hp : ν ≠ 0) (hK : Row M 1 D.K) (hH : Row M (D.s/2) D.H)
    (hs : (∑ i,M.r i^2)=4*ν.real univ) (hw : ∀ i, Budget ν M (D.s/2) i L (W i))
    {U V X : Y → Mat I}
    (h : ∀ y,Sized D M (U y) ∧ Sized D M (V y) ∧ Sized D M (X y) ∧
      ∀ i, Anchored D M (U y) (V y) (X y) (W i y)) :
    ∃ y, |radial (V y) 1+radial (X y) 1-2*radial (U y) 1|≤4*rate D*L := by
  obtain ⟨y,hy⟩ := one_shift hp hH hs hw
  obtain ⟨ha,hb,hc,hh⟩ := h y
  exact ⟨y,(reduce_central ha.skew hb.skew hc.skew
    (fun _ ht i => rooted_gap hK ha hb hc (hh i) i ht)).trans hy⟩

end UV.SlabPhoton.FiniteHop

end

/-! Physical periodic distance on the four-dimensional locked chart. Lifts need not stay inside the chosen cell. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

abbrev V := OSFourSpace
abbrev Frame := NormalReciprocalBasis
abbrev Net (b : Frame) := NormalReciprocalLattice b
variable (b : Frame)
def sep (x y : V) := Metric.infDist (x-y) ((Net b) : Set V)

theorem sep_pos (x y : V) : 0≤sep b x y := Metric.infDist_nonneg
theorem sep_self (x : V) : sep b x x=0 := by
  exact Metric.infDist_zero_of_mem (by rw [sub_self]; exact Submodule.zero_mem _)
theorem sep_cont : Continuous (fun p : V × V => sep b p.1 p.2) :=
  (Metric.continuous_infDist_pt _).comp (continuous_fst.sub continuous_snd)

theorem sep_le (x y : V) (w : Net b) :
    sep b x y ≤ ‖(w:V)+(y-x)‖ := by
  apply (Metric.infDist_le_dist_of_mem (x:=x-y) (s:=(Net b : Set V)) w.property).trans_eq
  rw [dist_comm,dist_eq_norm]
  congr 1
  abel

theorem short (x y : V) : ∃ w : Net b,sep b x y=‖(w:V)+(y-x)‖ := by
  have hc : IsClosed ((Net b) : Set V) :=
    by change IsClosed ((Net b).toAddSubgroup : Set V); exact AddSubgroup.isClosed_of_discrete
  obtain ⟨w,hw,he⟩ := hc.exists_infDist_eq_dist ⟨0,Submodule.zero_mem _⟩ (x-y)
  refine ⟨⟨w,hw⟩,he.trans ?_⟩
  rw [dist_comm,dist_eq_norm]
  congr 1
  change w-(x-y)=w+(y-x)
  abel

theorem sep_symm (x y : V) : sep b x y=sep b y x := by
  have h (a c : V) : sep b a c ≤ sep b c a := by
    obtain ⟨w,hw⟩ := short b c a
    rw [hw,←norm_neg]
    apply (sep_le b a c (-w)).trans_eq
    rw [Submodule.coe_neg]
    congr 1
    abel
  exact le_antisymm (h x y) (h y x)

theorem sep_tri (x y z : V) : sep b x z≤sep b x y+sep b y z := by
  obtain ⟨u,hu⟩ := short b x y
  obtain ⟨v,hv⟩ := short b y z
  rw [hu,hv]
  apply (sep_le b x z (u+v)).trans
  rw [Submodule.coe_add,show (u:V)+v+(z-x)=((u:V)+(y-x))+((v:V)+(z-y)) by abel]
  exact norm_add_le ..

end UV.SlabPhoton.Periodic

end

/-! The normalized preparation uses the full physical volume. Unfolding and shifting this cell are exact measure identities. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

variable (b : Frame)

theorem unfold_cell (f : V → ℝ≥0∞) (hf : Measurable f) (d : V) :
    (∫⁻ x, ∑' w : Net b,f ((w:V)+x+d) ∂cellVolume b)=∫⁻ z,f z := by
  rw [lintegral_tsum (f:=fun (w : Net b) (x : V) => f ((w:V)+x+d))
    (fun w => (hf.comp ((measurable_const.add measurable_id).add_const d)).aemeasurable)]
  letI : MeasurableVAdd (Net b) V :=
    inferInstanceAs (MeasurableVAdd (Net b).toAddSubgroup V)
  letI : VAddInvariantMeasure (Net b) V volume :=
    inferInstanceAs (VAddInvariantMeasure (Net b).toAddSubgroup V volume)
  exact ((ZSpan.isAddFundamentalDomain b volume).lintegral_eq_tsum''
    (fun z => f (z+d))).symm.trans (lintegral_add_right_eq_self _ d)

theorem cell_ne : cellVolume b≠0 := by
  letI : VAddInvariantMeasure (Net b) V volume :=
    inferInstanceAs (VAddInvariantMeasure (Net b).toAddSubgroup V volume)
  intro h
  have he := congrArg (fun ν : Measure V => ν univ) h
  simp only [cellVolume,Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at he
  exact (ZSpan.isAddFundamentalDomain b volume).measure_ne_zero
    (NeZero.ne (volume : Measure V)) he

theorem cell_pos : 0 < (cellVolume b).real univ := by
  haveI : NeZero (cellVolume b) := ⟨cell_ne b⟩
  exact measureReal_univ_pos

theorem cell_hit (x : V) (w : Net b) :
    ((w:V)+x ∈ ZSpan.fundamentalDomain b) ↔ w= -ZSpan.floor b x :=
  ZSpan.vadd_mem_fundamentalDomain b w x

theorem select_image (x : V) : (((-ZSpan.floor b x : Net b) : V)+x)=ZSpan.fract b x := by
  rw [ZSpan.fract_apply,Submodule.coe_neg];abel

theorem fold_cell (f : V → ℝ≥0∞) (x : V) :
    (∑' w : Net b,(ZSpan.fundamentalDomain b).indicator f ((w:V)+x)) = f (ZSpan.fract b x) := by
  rw [tsum_eq_single (-ZSpan.floor b x)]
  · rw [select_image,indicator_of_mem (ZSpan.fract_mem_fundamentalDomain b x)]
  intro w hw
  exact indicator_of_notMem (mt (cell_hit b x w).mp hw) _

theorem fract_meas : Measurable (ZSpan.fract b) := by
  intro S hs
  change MeasurableSet S at hs
  have he : (ZSpan.fract b) ⁻¹' S =
      ⋃ w : Net b,(fun x => (w:V)+x) ⁻¹' (ZSpan.fundamentalDomain b ∩ S) := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,cell_hit,exists_eq_left,select_image]
  rw [he]
  exact MeasurableSet.iUnion fun _ => ((ZSpan.fundamentalDomain_measurableSet b).inter hs).preimage
    (measurable_const.add measurable_id)

theorem roll (d : V) :
    MeasurePreserving (fun x => ZSpan.fract b (x+d)) (cellVolume b) (cellVolume b) := by
  have hm : Measurable (fun x : V => ZSpan.fract b (x+d)) := (fract_meas b).comp (measurable_id.add_const d)
  refine ⟨hm,?_⟩
  ext S hs
  let f := S.indicator (fun _ : V => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hs
  have hh := unfold_cell b ((ZSpan.fundamentalDomain b).indicator f)
    (hf.indicator (ZSpan.fundamentalDomain_measurableSet b)) d
  simp_rw [add_assoc,fold_cell] at hh
  rw [lintegral_indicator (ZSpan.fundamentalDomain_measurableSet b)] at hh
  change (∫⁻ x,f (ZSpan.fract b (x+d)) ∂cellVolume b)=∫⁻ x,f x ∂cellVolume b at hh
  rw [←lintegral_map hf hm] at hh
  simpa [f,lintegral_indicator hs] using hh

end UV.SlabPhoton.Periodic

end

/-! One integrable radial majorant for every spatial period. Unfolding bounds a row by a full-cover integral independently of the volume. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

def fade (s : ℝ) (x : V) := Real.exp (-s*‖x‖)
def mass (s : ℝ) := ∫ x,fade s x
theorem mass_nonneg (s : ℝ) : 0≤mass s := integral_nonneg fun _ => (Real.exp_pos _).le
theorem fade_cont (s : ℝ) : Continuous (fade s) := by unfold fade;fun_prop
theorem fade_int {s : ℝ} (hs : 0<s) : Integrable (fade s) := by
  apply (integrable_fun_norm_addHaar (E:=V) volume (f:=fun r => Real.exp (-s*r))).mpr
  simpa only [V,OSFourSpace,finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,smul_eq_mul,
    Real.rpow_natCast,Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=((3:ℕ):ℝ)) (by norm_num)
      (by norm_num) hs)

variable (b : Frame)
theorem sep_shift {s : ℝ} (hs : 0<s) (x : V) :
    Integrable (fun y => Real.exp (-s*sep b x y)) (cellVolume b) ∧
    (∫ y,Real.exp (-s*sep b x y) ∂cellVolume b) ≤ mass s := by
  have hm : Continuous (fun y => Real.exp (-s*sep b x y)) :=
    (continuous_const.mul ((sep_cont b).comp (continuous_const.prodMk continuous_id))).rexp
  have hi : Integrable (fun y => Real.exp (-s*sep b x y)) (cellVolume b) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ (fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sep_pos b x y))))
  refine ⟨hi,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mass_nonneg _)).mp
  rw [mass,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ofReal_integral_eq_lintegral_ofReal (fade_int hs) (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ←unfold_cell b _ (fade_cont s).measurable.ennreal_ofReal (-x)]
  apply lintegral_mono
  intro y
  obtain ⟨w,hw⟩ := short b x y
  apply le_trans _ (ENNReal.le_tsum w)
  simp only [hw,fade,sub_eq_add_neg,add_assoc,le_refl]

end UV.SlabPhoton.Periodic

end

/-! Packing of disjoint unit balls gives a uniform sum at every translated lattice center, independent of the cell or mesh. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Metric
def Spaced (b : Frame) := ∀ w : Net b,w≠0 → 2≤‖(w:V)‖
def ballMass := (volume : Measure V).real (ball 0 1)
def ceiling (s : ℝ) := (Real.exp s*mass s)/ballMass
theorem ball_pos : 0<ballMass := ENNReal.toReal_pos (measure_ball_pos volume (0:V) (show (0:ℝ)<1 by norm_num)).ne' measure_ball_lt_top.ne
theorem ceiling_nonneg (s : ℝ) : 0≤ceiling s :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (mass_nonneg _)) ball_pos.le

variable {b : Frame} (hb : Spaced b) {s : ℝ} (hs : 0<s) (z : V)
def piece (s : ℝ) (p : V) := (ball p 1).indicator (fun _ => fade s p)

theorem piece_int (p : V) : Integrable (piece s p) :=
  (integrableOn_const (s:=ball p 1) (C:=fade s p) measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
theorem piece_value (p : V) : (∫ x,piece s p x)=fade s p*ballMass := by
  rw [piece,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_comm]
  unfold ballMass
  have he : ball (0:V) 1 = (fun x => p+x) ⁻¹' ball p 1 := by
    ext x
    simp only [mem_ball,mem_preimage,dist_eq_norm,sub_zero,add_sub_cancel_left]
  rw [he,measureReal_def,measureReal_def,measure_preimage_add]

include hb hs
theorem packing (S : Finset (Net b)) : (∑ w∈S,fade s ((w:V)+z)) ≤ ceiling s := by
  classical
  let p := fun w : Net b => (w:V)+z
  have h (x : V) : (∑ w∈S, piece s (p w) x) ≤ Real.exp s*fade s x := by
    by_cases hh : ∃ w∈S,x∈ball (p w) 1
    · obtain ⟨w,hw,hx⟩ := hh
      rw [Finset.sum_eq_single_of_mem w hw]
      · rw [piece,indicator_of_mem hx,fade,fade,←Real.exp_add,Real.exp_le_exp]
        have ht := dist_triangle x (p w) 0
        rw [dist_zero_right,dist_zero_right] at ht
        nlinarith [mem_ball.mp hx]
      intro v _ hv
      apply indicator_of_notMem
      intro hy
      have hd := hb (w-v) (sub_ne_zero.mpr (Ne.symm hv))
      have he : dist (p w) (p v)=‖((w-v : Net b):V)‖ := by
        rw [dist_eq_norm,Submodule.coe_sub]
        unfold p;rw [add_sub_add_right_eq_sub]
      have ht := dist_triangle (p w) x (p v)
      rw [he,dist_comm (p w)] at ht
      linarith [mem_ball.mp hy,mem_ball.mp hx]
    push Not at hh
    rw [Finset.sum_eq_zero (f:=fun w => piece s (p w) x) fun w hw => indicator_of_notMem (hh w hw) _]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have ha := integral_mono
    (integrable_finset_sum S fun w _ => piece_int (s:=s) (p w)) ((fade_int hs).const_mul _) h
  rw [integral_finset_sum S (fun w _ => piece_int _),integral_const_mul] at ha
  simp_rw [piece_value] at ha
  rw [ceiling,le_div_iff₀ ball_pos,Finset.sum_mul]
  exact ha

theorem packed :
    Summable (fun w : Net b => fade s ((w:V)+z)) ∧
    (∑' w : Net b,fade s ((w:V)+z))≤ceiling s := by
  have h := summable_of_sum_le (f:=fun w : Net b => fade s ((w:V)+z))
    (fun _ => (Real.exp_pos _).le) (packing hb hs z)
  exact ⟨h,le_of_tendsto h.hasSum (Eventually.of_forall (packing hb hs z))⟩

end UV.SlabPhoton.Periodic

end

/-! A Gaussian row and its displacement moments are summable over all winding images. The envelope preserves the physical width in the determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Real UV.BoundedHop
variable {b : Frame} {a : ℝ}
def peak (a : ℝ) := exp (25*a^2) / ((4*π*a^2)^2*a^2)
def pixels (a : ℝ) := peak a * ceiling 1

theorem peak_nonneg (a : ℝ) : 0≤peak a := by unfold peak;positivity
theorem pixels_nonneg (a : ℝ) : 0≤pixels a := mul_nonneg (peak_nonneg _) (ceiling_nonneg _)

theorem lift_nn (a : ℝ) (v : V) : 0≤liftSize a v := by
  rw [liftSize,density_eq];positivity

theorem fade_major (ha : 0<a) (v : V) : liftSize a v≤peak a*fade 4 v := by
  let x := ‖v‖
  have h : x + -x^2/(4*a^2) ≤ 25*a^2 + -4*x := by
    field_simp
    nlinarith [sq_nonneg (x-10*a^2)]
  have hh : x * exp (-x^2/(4*a^2)) ≤ exp (25*a^2)*exp (-4*x) := by
    apply (mul_le_mul_of_nonneg_right (show x ≤ exp x by linarith [Real.add_one_le_exp x])
      (exp_pos _).le).trans
    rw [←exp_add,←exp_add]
    exact exp_le_exp.mpr h
  have hc : 0< (4*π*a^2)^2*a^2 := by positivity
  rw [liftSize,density_eq,peak,fade]
  convert div_le_div_of_nonneg_right hh hc.le using 1 <;> dsimp [x] <;> ring

def path (x y : V) (w : Net b) := (w:V)+(y-x)

theorem folded (hb : Spaced b) (ha : 0<a) (x y : V) :
    (∑' w : Net b, liftSize a (path x y w))≤pixels a * exp (-3*sep b x y) := by
  obtain ⟨hi,hv⟩ := packed hb (show (0:ℝ)<1 by norm_num) (y-x)
  let c := peak a*exp (-3*sep b x y)
  have hc : 0≤c := mul_nonneg (peak_nonneg _) (exp_pos _).le
  apply le_trans _ ((mul_le_mul_of_nonneg_left hv hc).trans_eq ?_)
  · rw [←tsum_mul_left]
    refine (lift_sum b ha (y-x)).tsum_le_tsum (fun w => ?_) (hi.mul_left c)
    apply (fade_major ha _).trans
    dsimp only [c]
    rw [mul_assoc,fade,fade,←exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (peak_nonneg _)
    unfold path
    linarith [sep_le b x y w]
  unfold pixels c
  ring

theorem folded_moment (hb : Spaced b) (ha : 0<a) (x y : V) (j : ℕ) :
    Summable (fun w : Net b => ‖path x y w‖^j*liftSize a (path x y w)) ∧
    (∑' w : Net b, ‖path x y w‖^j*liftSize a (path x y w))≤liftCost a j*pixels (2*a) := by
  have hh := (lift_sum b (show 0<2*a by positivity) (y-x)).mul_left (liftCost a j)
  have hp := hh.of_nonneg_of_le
    (fun w => mul_nonneg (pow_nonneg (norm_nonneg (path x y w)) j) (lift_nn a (path x y w)))
    (fun w => lift_moment ha j (path x y w))
  refine ⟨hp,(hp.tsum_le_tsum (fun w => lift_moment ha j (path x y w)) hh).trans ?_⟩
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (lift_cost_pos ..)
  exact (folded hb (show 0<2*a by positivity) x y).trans (mul_le_of_le_one_right (pixels_nonneg _)
    (exp_le_one_iff.mpr (by nlinarith [sep_pos b x y])))

end UV.SlabPhoton.Periodic

end

/-! Exact integral of the spin operator norm in four Euclidean dimensions. This is half the Hilbert–Schmidt weight used for majorants. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Real
open scoped Matrix.Norms.L2Operator

theorem spin_norm {a : ℝ} (ha : 0<a) (x : V) :
    ‖spinKernel a x‖=‖x‖*density a x/(2*a^2) := by
  rw [spinKernel,norm_smul,Real.norm_of_nonneg (div_nonneg (density_pos ha _).le
    (by positivity)),wilson_slash_opnorm]
  ring

theorem power_constant {a : ℝ} (ha : 0<a) :
    ((4*a^2)⁻¹:ℝ)^(-(1+(3:ℝ)/2))=(2*a)^5 := by
  rw [Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
    show 4*a^2=(2*a)^2 by ring,←Real.rpow_natCast_mul (by positivity : 0≤2*a)]
  norm_num

theorem mass_identity {a : ℝ} (ha : 0<a) :
    Integrable (fun x => ‖spinKernel a x‖) ∧
    (∫ x,‖spinKernel a x‖)=3*Real.sqrt π/(4*a) := by
  have h := massless_gaussian_integral (d:=3) (b:=(4*a^2)⁻¹) (by norm_num) (by positivity)
  have hh : Real.Gamma (1+3/2)=3/4*Real.sqrt π := by
    rw [show (1:ℝ)+3/2=(1/2+1)+1 by norm_num,Gamma_add_one (by norm_num),
      Gamma_add_one (by norm_num),Gamma_one_half_eq]
    ring
  rw [power_constant ha,hh] at h
  norm_num only [show (3:ℝ)-2=1 by norm_num, Real.rpow_one] at h
  simp_rw [spin_norm ha]
  refine ⟨?_,?_⟩
  · simpa only [pow_one] using (density_moment ha 1).div_const (2*a^2)
  have h₁ (x : V) : ‖x‖*density a x/(2*a^2)=
      (‖x‖*Real.exp (-((4*a^2)⁻¹)*‖x‖^2))/((4*π*a^2)^2*(2*a^2)) := by
    rw [density_eq,show -‖x‖^2/(4*a^2)= -((4*a^2)⁻¹)*‖x‖^2 by ring]
    ring
  simp_rw [h₁]
  rw [integral_div,h]
  field_simp
  ring

end UV.SlabPhoton.Periodic

end

/-! The square physical torus has period 2πR and zero-mean frequencies k/R in the locked orthonormal frame. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Real UV.RelativeSoft
def frame {R : ℝ} (hr : 0<R) : Frame :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.unitsSMul
    (fun _ => Units.mk0 (2*π*R) (by positivity))

def physical {R : ℝ} (hr : 0<R) := ChordFrame.ofBasis (frame hr)
theorem physical_frame {R : ℝ} (hr : 0<R) : (physical hr).basis=frame hr := rfl

variable {R : ℝ} (hr : 0<R)
theorem frame_axis (i j : Fin 4) : frame hr i j=if j=i then (2*π*R) else 0 := by
  by_cases h : j=i <;> simp [frame,Module.Basis.unitsSMul_apply,Units.smul_def,
    EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,h]

theorem grid (w : Net (frame hr)) (j : Fin 4) :
    ∃ n : ℤ,(w:V) j = n*(2*π*R) := by
  have hh (x : V) (hx : x ∈ Net (frame hr)) : ∃ n : ℤ,x j = n*(2*π*R) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [frame_axis]
      split
      · exact ⟨1,by simp⟩
      · exact ⟨0,by simp⟩
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n,hn⟩ := hx
      obtain ⟨m,hm⟩ := hy
      exact ⟨n+m,by rw [PiLp.add_apply,hn,hm,Int.cast_add,add_mul]⟩
    | smul n x _ hx =>
      obtain ⟨m,hm⟩ := hx
      exact ⟨n*m,by rw [PiLp.smul_apply,zsmul_eq_mul,hm,Int.cast_mul,←mul_assoc (n:ℝ)]⟩
  exact hh w w.property

theorem period_gap (h : 1≤R) : Spaced (frame hr) := by
  intro w hw
  obtain ⟨j,hj⟩ : ∃ j : Fin 4, (w:V) j ≠ 0 := by
    by_contra! he
    apply hw
    ext i
    exact he i
  obtain ⟨n,hn⟩ := grid hr w j
  have hu : 1 ≤ |(n:ℝ)| := by
    have hne : n≠0 := by intro he; apply hj; simp [hn,he]
    exact_mod_cast Int.one_le_abs hne
  apply le_trans _ (PiLp.norm_apply_le (w:V) j)
  rw [Real.norm_eq_abs,hn,abs_mul,abs_of_pos (by positivity : 0<2*π*R)]
  exact (show (2:ℝ)≤2*π*R by nlinarith [Real.pi_gt_three]).trans
    (le_mul_of_one_le_left (by positivity) hu)

theorem grid_vector (j : Fin 4) : (frame hr j)∈Net (frame hr) :=
  Submodule.subset_span (mem_range_self j)

end UV.SlabPhoton.Periodic

end

/-! Measurable finite meshes of the actual cell. There is no regularity assumption on their weights and empty cells cause no singular factors. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Metric
open scoped Classical
variable {I : Type} {b : Frame} {ε : ℝ}

structure Partition (b : Frame) (ε : ℝ) (I : Type) where
  pt : I → V
  pick : V → I
  meas : ∀ i,MeasurableSet {x | pick x=i}
  near : ∀ x ∈ ZSpan.fundamentalDomain b,dist x (pt (pick x))≤ε

theorem finite_choice (s : Finset V) (ε : ℝ) :
    ∃ f : V → V, Measurable f ∧ (∀ x,f x ∈ insert 0 s) ∧
      ∀ x v,v∈s → dist x v<ε → dist x (f x)≤ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,measurable_const,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨f,hf,hg,h⟩ := ih
    refine ⟨fun x => if x ∈ ball a ε then a else f x,
      Measurable.ite measurableSet_ball measurable_const hf,?_,?_⟩
    · intro x
      have h' := hg x
      dsimp only
      split
      · simp
      simp only [Finset.mem_insert] at h' ⊢
      tauto
    · intro x v hv hd
      dsimp only
      split
      · exact (mem_ball.mp ‹_›).le
      next h' =>
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact False.elim (h' (mem_ball.mpr hd))
        exact h x v hv hd

theorem exists_partition (b : Frame) (he : 0<ε) :
    ∃ s : Finset V, Nonempty (Partition b ε s) := by
  classical
  have hc := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun x : V => ball x ε)
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self he⟩)
  obtain ⟨f,hf,hg,h⟩ := finite_choice s ε
  let pick := fun x => (⟨f x,hg x⟩ : ↥(insert 0 s))
  refine ⟨insert 0 s,⟨⟨Subtype.val,pick,?_,?_⟩⟩⟩
  · intro i
    simp only [Subtype.ext_iff,pick]
    exact hf (measurableSet_singleton _)
  · intro x hx
    obtain ⟨v,hv,hx'⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
    exact h x v hv (mem_ball.mp hx')

variable (P : Partition b ε I)
def atom (i : I) := {x | P.pick x=i}
def amount (i : I) := (cellVolume b).real (atom P i)
def shifted (y x : V) := P.pick (ZSpan.fract b (x+ -y))
def sample (y : V) (i : I) := P.pt i+y

theorem atom_meas (i : I) : MeasurableSet (atom P i) := P.meas i
theorem amount_nn (i : I) : 0≤amount P i := measureReal_nonneg

theorem shifted_meas (y : V) (i : I) : MeasurableSet {x | shifted P y x=i} :=
  (roll b (-y)).measurable (P.meas i)

theorem shifted_amount (y : V) (i : I) :
    (cellVolume b).real {x | shifted P y x=i} = amount P i := by
  have h := (roll b (-y)).measure_preimage (atom_meas P i).nullMeasurableSet
  exact congrArg ENNReal.toReal h

theorem sample_near (y x : V) :
    ∃ w : Net b,dist ((w:V)+x) (sample P y (shifted P y x))≤ε := by
  refine ⟨-ZSpan.floor b (x+ -y),?_⟩
  have he := P.near _ (ZSpan.fract_mem_fundamentalDomain b (x+ -y))
  rw [show (((-ZSpan.floor b (x+ -y) : Net b):V)+x)=ZSpan.fract b (x+ -y)+y by
    rw [←select_image];abel,sample,dist_add_right]
  exact he

end UV.SlabPhoton.Periodic

end

/-! Weighted row estimates at every displacement and every positive exponential rate. The fourfold spin counting factor is retained. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Real UV.SlabPhoton.FiniteHop
variable {I : Type} [Fintype I] {b : Frame} {ε : ℝ} (P : Partition b ε I)

theorem quadrature (f : I → ℝ) :
    Integrable (fun x => f (P.pick x)) (cellVolume b) ∧
    (∫ x,f (P.pick x) ∂cellVolume b)=∑ i,amount P i*f i := by
  classical
  let g (i : I) := (atom P i).indicator (fun _ => f i)
  have hg (i : I) : Integrable (g i) (cellVolume b) :=
    (integrable_const _).indicator (atom_meas P i)
  have he (x) : f (P.pick x)=∑ i,g i x := by
    rw [Finset.sum_eq_single (P.pick x)]
    · exact (indicator_of_mem (show x∈atom P (P.pick x) from rfl) (fun _ => f (P.pick x))).symm
    · intro i _ hi
      exact indicator_of_notMem (show x∉atom P i from Ne.symm hi) _
    · simp
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => hg i)]
  refine ⟨integrable_finset_sum _ (fun i _ => hg i),Finset.sum_congr rfl fun i _ => ?_⟩
  unfold g
  rw [integral_indicator (atom_meas P i),setIntegral_const,smul_eq_mul]
  rfl

theorem sum_amount : (∑ i,amount P i)=(cellVolume b).real univ := by
  simpa using (quadrature P (fun _ => 1)).2.symm

def spreadCost (s : ℝ) := Real.exp s*mass s
omit [Fintype I] in
theorem spreadCost_nn (s : ℝ) : 0≤spreadCost s :=
  mul_nonneg (Real.exp_pos _).le (mass_nonneg _)

theorem quadrature_row {s : ℝ} (hs : 0<s) (he : ε≤1) (x : V) :
    (∑ j,amount P j*exp (-s*sep b x (P.pt j)))≤spreadCost s := by
  obtain ⟨hf,hg⟩ := quadrature P (fun j => exp (-s*sep b x (P.pt j)))
  obtain ⟨hi,hh⟩ := sep_shift b hs x
  rw [←hg,spreadCost]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  rw [←integral_const_mul]
  apply integral_mono_ae hf (hi.const_mul _)
  filter_upwards [ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet b)] with y hy
  have h : sep b (P.pt (P.pick y)) y≤1 := by
    apply (sep_le b _ _ 0).trans
    rw [Submodule.coe_zero,zero_add,←dist_eq_norm]
    exact (P.near y hy).trans he
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sep_tri b x (P.pt (P.pick y)) y])

def mesh : Mesh (I × Fin 4) where
  r i := Real.sqrt (amount P i.1)
  d i j := sep b (P.pt i.1) (P.pt j.1)
  r0 _ := sqrt_nonneg _
  d0 _ _ := sep_pos ..
  diag _ := sep_self ..
  symm _ _ := sep_symm ..
  triangle _ _ _ := sep_tri ..

theorem mesh_total : (∑ i, (mesh P).r i^2) = 4*(cellVolume b).real univ := by
  rw [Fintype.sum_prod_type]
  simp only [mesh,Real.sq_sqrt (amount_nn ..),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum,sum_amount]

theorem mesh_row {s : ℝ} (hs : 0<s) (he : ε≤1) :
    Row (mesh P) s (4*spreadCost s) := by
  intro i
  rw [Fintype.sum_prod_type]
  simp only [decay,mesh,Real.sq_sqrt (amount_nn ..),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (quadrature_row P hs he (P.pt i.1)) (by norm_num)

end UV.SlabPhoton.Periodic

end

/-! The periodized Wilson kernel has a jointly continuous spin entry even across the seam of the periodic cell. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Real
variable {b : Frame} {a : ℝ} {A : V → V}

theorem lift_local (ha : 0<a) (x : V) (w : V) {D : ℝ} (hD : ‖x‖≤D) :
    liftSize a (w+x)≤peak a*exp D*fade 1 w := by
  apply (fade_major ha _).trans
  rw [mul_assoc,fade,fade,←exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (peak_nonneg _)
  have h := norm_sub_le (w+x) x
  rw [add_sub_cancel_right] at h
  linarith [norm_nonneg (w+x)]

theorem entry_continuous (hb : Spaced b) (ha : 0<a) (e : ℝ)
    (hA : Continuous A) (i j : Fin 4) :
    Continuous (fun p : V × V => endpointSpin b a e A p.1 p.2 (i,j)) := by
  let v := fun (w : Net b) (p : V × V) => (w:V)+(p.2-p.1)
  let f := fun (w : Net b) (p : V × V) => liftedEntry a e A p.1 (v w p) i j
  have h (w : Net b) : Continuous (f w) := by
    have hv : Continuous (v w) := continuous_const.add (continuous_snd.sub continuous_fst)
    apply ((chord_continuous e hA).comp (continuous_fst.prodMk hv)).mul
    simp only [spinKernel,diracSlash,Matrix.smul_apply, Matrix.sum_apply]
    unfold density wilsonHeatWindow; fun_prop
  have hu : Summable (fun w : Net b => fade 1 (w:V)) := by
    simpa only [add_zero] using (packed hb (show (0:ℝ)<1 by norm_num) 0).1
  simp_rw [entry_sum b ha]
  rw [continuous_iff_continuousAt]
  intro p
  let D := ‖p.2-p.1‖+1
  let S := {z : V × V | ‖z.2-z.1‖ < D}
  have hn : S ∈ 𝓝 p := (isOpen_lt (continuous_snd.sub continuous_fst).norm
    continuous_const).mem_nhds (show ‖p.2-p.1‖<D from lt_add_one _)
  apply ContinuousOn.continuousAt (s:=S) _ hn
  exact continuousOn_tsum (fun w => (h w).continuousOn) (hu.mul_left (peak a*exp D))
    fun w x hx => (lift_entry_le ha e A x.1 (v w x) i j).trans
      (lift_local ha (x.2-x.1) (w:V) (le_of_lt hx))

theorem cell_rebase (hp : LatticePeriodic b A) (ha : 0<a) (e : ℝ)
    (x y : V) (u v : Net b) (i j : Fin 4) :
    endpointSpin b a e A ((u:V)+x) ((v:V)+y) (i,j) =
    endpointSpin b a e A x y (i,j) := by
  rw [entry_sum b ha,entry_sum b ha]
  apply Eq.trans _ ((Equiv.addRight (v-u)).tsum_eq
    (fun w : Net b => liftedEntry a e A x ((w:V)+(y-x)) i j))
  apply tsum_congr
  intro w
  change _ = liftedEntry a e A x (((w+(v-u):Net b):V)+(y-x)) i j
  rw [Submodule.coe_add,Submodule.coe_sub,
    show (w:V)+(v+y-(u+x))=(w:V)+(v-u : V)+(y-x) by abel]
  have he (z : V) : chordPhase e A (u+x) z=chordPhase e A x z := by
    unfold chordPhase
    simp_rw [add_assoc (u:V) x,hp u]
  rw [liftedEntry,he]
  rfl

end UV.SlabPhoton.Periodic

end

/-! Compactness of one cell gives a common modulus for simultaneous endpoint approximation, including arbitrary common translations of the mesh. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {b : Frame} {a : ℝ} {A : V → V}

theorem uniform_entry (hb : Spaced b) (ha : 0<a) (e : ℝ)
    (hA : Continuous A) (hp : LatticePeriodic b A) (i j : Fin 4) :
    UniformContinuous (fun p : V × V => endpointSpin b a e A p.1 p.2 (i,j)) := by
  rw [Metric.uniformContinuous_iff]
  intro c hc
  let f := fun p : V × V => endpointSpin b a e A p.1 p.2 (i,j)
  have hk := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  obtain ⟨δ,hd,h⟩ := Metric.mem_uniformity_dist.mp
    ((hk.prod hk).uniformContinuousAt_of_continuousAt f
      (fun _ _ => (entry_continuous hb ha e hA i j).continuousAt) (Metric.dist_mem_uniformity hc))
  refine ⟨δ,hd,?_⟩
  rintro ⟨x,y⟩ ⟨x',y'⟩ hxy
  let u := -ZSpan.floor b x
  let v := -ZSpan.floor b y
  have hl : dist ((u:V)+x,(v:V)+y) ((u:V)+x',(v:V)+y')<δ := by
    simpa only [Prod.dist_eq,dist_add_left] using hxy
  have hx : (u:V)+x∈closure (ZSpan.fundamentalDomain b) :=
    subset_closure ((cell_hit b x u).mpr rfl)
  have hy : (v:V)+y∈closure (ZSpan.fundamentalDomain b) :=
    subset_closure ((cell_hit b y v).mpr rfl)
  have ht : dist (f ((u:V)+x,(v:V)+y)) (f ((u:V)+x',(v:V)+y')) < c := h hl ⟨hx,hy⟩
  simpa only [f,cell_rebase hp ha e] using ht

end UV.SlabPhoton.Periodic

end

/-! Finite measurable cells on the physical measure. No lower bound on the cell masses is needed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


variable {X I : Type} [MeasurableSpace X]

structure Labelling (X I : Type) [MeasurableSpace X] where
  site : X → I
  measurable : ∀ i, MeasurableSet {x | site x = i}

variable (μ : Measure X) [IsFiniteMeasure μ] (q : Labelling X I)
def sensor (i : I) : Lp ℂ 2 μ :=
  indicatorConstLp 2 (q.measurable i) (measure_ne_top μ _) (1:ℂ)

def weight (i : I) := μ.real {x | q.site x=i}

theorem sensor_read (i : I) (f : Lp ℂ 2 μ) :
    ⟪sensor μ q i,f⟫ = ∫ x in {x | q.site x=i},f x ∂μ := by
  rw [sensor,L2.inner_indicatorConstLp_one]

omit [IsFiniteMeasure μ] in
theorem finite_coe (v : I → Lp ℂ 2 μ) (s : Finset I) :
    ∀ᵐ x ∂μ,(∑ i∈s, v i : Lp ℂ 2 μ) x = ∑ i∈s,v i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact Lp.coeFn_zero ℂ 2 μ
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (v a) (∑ i∈s,v i),ih] with x hx hi
    rw [hx,Pi.add_apply,hi]

variable [Fintype I]
def packet (z : I → ℂ) : Lp ℂ 2 μ := ∑ i,z i • sensor μ q i

theorem packet_coe (z : I → ℂ) : ∀ᵐ x ∂μ,packet μ q z x=z (q.site x) := by
  classical
  have hs (i : I) : ∀ᵐ x ∂μ, (z i • sensor μ q i : Lp ℂ 2 μ) x =
      if q.site x=i then z i else 0 := by
    have h : ⇑(sensor μ q i) =ᵐ[μ] {x | q.site x=i}.indicator (fun _ => (1:ℂ)) :=
      indicatorConstLp_coeFn
    filter_upwards [h,Lp.coeFn_smul (z i) (sensor μ q i)] with x hx hy
    rw [hy,Pi.smul_apply,hx,smul_eq_mul]
    by_cases he : q.site x=i <;> simp [indicator,he]
  filter_upwards [finite_coe μ (fun i => z i • sensor μ q i) Finset.univ,
    ae_all_iff.mpr hs] with x hx h
  unfold packet
  rw [hx]
  simp only [h,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem packet_read (z : I → ℂ) (i : I) :
    ⟪sensor μ q i,packet μ q z⟫ = (weight μ q i:ℂ) * z i := by
  rw [sensor_read]
  have h : (∫ x in {x | q.site x=i},packet μ q z x ∂μ) =
      ∫ _ in {x | q.site x=i},z i ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (packet_coe μ q z),ae_restrict_mem (q.measurable i)]
      with x hx hi
    rw [hx,show q.site x=i from hi]
  rw [h,setIntegral_const,Complex.real_smul,weight]

end UV.SlabPhoton.Cells

end

/-! A measurable kernel obtained by sampling any bounded matrix on a finite labelling. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


variable {X I : Type} [MeasurableSpace X] [Fintype I] (q : Labelling X I)
    (M : Matrix I I ℂ)

theorem read_measurable :
    Measurable (fun p : X × X => M (q.site p.1) (q.site p.2)) := by
  intro S _
  have h : (fun p : X × X => M (q.site p.1) (q.site p.2)) ⁻¹' S =
      ⋃ k ∈ {k : I × I | M k.1 k.2 ∈ S},
        {x | q.site x=k.1} ×ˢ {x | q.site x=k.2} := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion₂.mpr ⟨(q.site p.1,q.site p.2),hp,rfl,rfl⟩
    · intro hp
      obtain ⟨k,hk,hi,hj⟩ := mem_iUnion₂.mp hp
      change M (q.site p.1) (q.site p.2) ∈ S
      rw [show q.site p.1=k.1 from hi,show q.site p.2=k.2 from hj]
      exact hk
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun k _ =>
    (q.measurable k.1).prod (q.measurable k.2)

def sampled {C : ℝ} (hc : 0≤C) (h : ∀ i j,‖M i j‖≤C) : SlabKernel.Bounded X where
  val x y := M (q.site x) (q.site y)
  measurable := read_measurable q M
  bound := C
  nonneg := hc
  bounded _ _ := h _ _

end UV.SlabPhoton.Cells

end

/-! The row of a finite-valued spin kernel is an actual L² packet. The resulting finite rank decomposition is an identity of continuous operators. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


variable {X I : Type} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] (q : Labelling X I)

theorem row_read (K : SlabKernel.Bounded X) (M : Matrix I I ℂ)
    (hv : ∀ x y,K.val x y=M (q.site x) (q.site y)) (x : X) :
    SlabKernel.row μ K x = packet μ q (fun j => conj (M (q.site x) j)) := by
  apply Lp.ext
  filter_upwards [SlabKernel.row_coe μ K x,packet_coe μ q (fun j => conj (M (q.site x) j))]
    with y hy he
  rw [hy,he,hv]

theorem row_integral (K : SlabKernel.Bounded X) (M : Matrix I I ℂ)
    (hv : ∀ x y,K.val x y=M (q.site x) (q.site y)) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ,SlabKernel.operator μ K f x =
      ∑ j,M (q.site x) j*⟪sensor μ q j,f⟫ := by
  filter_upwards [SlabKernel.operator_pair_ae μ K f] with x hx
  rw [hx,row_read μ q K M hv,packet,sum_inner]
  simp only [inner_smul_left,starRingEnd_apply,star_star]

def column (M : Matrix I I ℂ) (m : ℝ) (j : I) :=
  packet μ q (fun i => -((m:ℂ)⁻¹*M i j))

theorem step_action (K : SlabKernel.Bounded X) (M : Matrix I I ℂ)
    (hv : ∀ x y,K.val x y=M (q.site x) (q.site y)) (m : ℝ) (f : Lp ℂ 2 μ) :
    nuclearOperator (sensor μ q) (column μ q M m) f =
      (-((m:ℂ)⁻¹)) • SlabKernel.operator μ K f := by
  let h := fun j => ⟪sensor μ q j,f⟫
  let v : I → Lp ℂ 2 μ := fun j => h j • column μ q M m j
  have he : nuclearOperator (sensor μ q) (column μ q M m) f = ∑ j,v j := by
    simp only [nuclearOperator,tsum_fintype,ContinuousLinearMap.sum_apply,
      nuclear_rank_one_apply,v,h]
  rw [he]
  apply Lp.ext
  have hy (j : I) : ∀ᵐ x ∂μ, v j x=h j*(-((m:ℂ)⁻¹*M (q.site x) j)) := by
    filter_upwards [Lp.coeFn_smul (h j) (column μ q M m j),
      packet_coe μ q (fun i => -((m:ℂ)⁻¹*M i j))] with x hx hk
    unfold v
    rw [hx,Pi.smul_apply,smul_eq_mul,column,hk]
  filter_upwards [finite_coe μ v Finset.univ,ae_all_iff.mpr hy,
    Lp.coeFn_smul (-(m:ℂ)⁻¹) (SlabKernel.operator μ K f),row_integral μ q K M hv f]
    with x hx hj hs hr
  rw [hx,hs,Pi.smul_apply,smul_eq_mul,hr,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hj];unfold h;ring

end UV.SlabPhoton.Cells

end

/-! Sylvester's identity converts arbitrary cell masses, including zero, into symmetric square-root weights without an inverse. Vanishing chiral diagonal restores the ordinary determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


open Matrix UV.WilsonCharge UV.CellSpectrum
variable {X I J : Type} [MeasurableSpace X] [Fintype I] [DecidableEq I]
    (μ : Measure X) [IsFiniteMeasure μ] (q : Labelling X I)
    (M : Matrix I I ℂ) (m : ℝ) (r : I → ℝ)

def weightedData : Matrix I I ℂ :=
  Matrix.of fun i j => (r i:ℂ)*(r j:ℂ)*(m:ℂ)⁻¹*M i j

theorem determinant_mass (hr : ∀ i,r i^2=weight μ q i) :
    schurNuclearDet (sensor μ q) (column μ q M m) =
      (1+weightedData M m r).det := by
  let C := diagonal (fun i => (r i:ℂ))
  let B := Matrix.of (fun i j => (r i:ℂ)*(m:ℂ)⁻¹*M i j)
  have h : weightedData M m r=B*C := by
    ext i j
    simp only [B,C,weightedData,of_apply,mul_diagonal]
    ring
  rw [h,det_one_add_mul_comm,schur_det_principal_minors,schurNuclearDet,tsum_fintype]
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.submatrix_apply,column,packet_read,C,B,diagonal_mul,of_apply,←hr,
    Complex.ofReal_pow]
  ring

variable [DecidableEq J] (d : HilbertBasis J ℂ (Lp ℂ 2 μ))
def traceData (K : SlabKernel.Bounded X) : TraceKernel J :=
  (0,(m:ℂ)⁻¹ • table μ d K)

omit [DecidableEq J] in
theorem trace_entry (K : SlabKernel.Bounded X) (i j : J) :
    matrixEntry (traceData μ m d K).2 i j =
      (m:ℂ)⁻¹ * ⟪d i,SlabKernel.operator μ K (d j)⟫ := rfl

theorem determinant_step (hr : ∀ i,r i^2=weight μ q i)
    (K : SlabKernel.Bounded X) (hv : ∀ x y,K.val x y=M (q.site x) (q.site y))
    (hd : ∀ i,⟪d i,SlabKernel.operator μ K (d i)⟫ = 0) :
    restoredHS (traceData μ m d K) = (1+weightedData M m r).det := by
  rw [←determinant_mass μ q M m r hr]
  apply det_table_eq d _ _ (summable_of_finite_support (Set.toFinite _)) _ rfl
  · intro i j
    rw [trace_entry,step_action μ q K M hv,inner_smul_right,neg_mul,neg_neg]
  intro i
  rw [trace_entry,hd,mul_zero]

end UV.SlabPhoton.Cells

end

/-! Uniform kernel error on a fixed torus controls the entire infinite Hilbert matrix. No uniformity of this continuity estimate in the period is needed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


open UV.WilsonCharge
variable {X J : Type} [MeasurableSpace X] [Countable J]
    (μ : Measure X) [IsFiniteMeasure μ] (m : ℝ) (d : HilbertBasis J ℂ (Lp ℂ 2 μ))

theorem operator_table_close (K L : SlabKernel.Bounded X)
    {c : ℝ} (hc : 0≤c) (h : ∀ x y,‖K.val x y-L.val x y‖≤c) :
    dist (table μ d K) (table μ d L) ≤ c * μ.real univ := by
  let E : SlabKernel.Bounded X := {
    val := fun x y => K.val x y-L.val x y
    measurable := K.measurable.sub L.measurable
    bound := c
    nonneg := hc
    bounded := h }
  have he := table_difference μ d E K L L 0 (fun x y => by
    simp only [E,zero_smul,sub_zero])
  rw [zero_smul,sub_zero] at he
  rw [dist_eq_norm,← he]
  exact table_bound μ d E

theorem table_limit {α : Type} {l : Filter α}
    (K : α → SlabKernel.Bounded X) (L : SlabKernel.Bounded X)
    (h : ∀ c : ℝ, 0<c → ∀ᶠ t in l,∀ x y,‖(K t).val x y-L.val x y‖≤c) :
    Tendsto (fun t => table μ d (K t)) l (𝓝 (table μ d L)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let c := ε/(1+μ.real univ)
  have hp : 0 < c := by unfold c;positivity
  filter_upwards [h c hp] with t ht
  apply (operator_table_close μ d (K t) L hp.le ht).trans_lt
  have hh : c*(1+μ.real univ)=ε := div_mul_cancel₀ _ (by positivity)
  linarith

theorem restored_limit [DecidableEq J] {α : Type} {l : Filter α}
    (K : α → SlabKernel.Bounded X) (L : SlabKernel.Bounded X)
    (h : ∀ c : ℝ, 0<c → ∀ᶠ t in l,∀ x y,‖(K t).val x y-L.val x y‖≤c) :
    Tendsto (fun t => restoredHS (traceData μ m d (K t))) l (𝓝 (restoredHS (traceData μ m d L))) := by
  simp only [restoredHS,traceData,Complex.exp_zero,one_mul]
  exact (hs_det_continuous.tendsto _).comp ((table_limit μ d K L h).const_smul _)

end UV.SlabPhoton.Cells

end

/-! Lifting the position cells to the four physical spin coordinates preserves each spatial mass exactly. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Cells
variable {I : Type} {b : Frame} {ε a : ℝ} (P : Partition b ε I)
    (y : V) (ha : 0<a) (e : ℝ) (A : V → V)
def sites : Labelling SpinPoint (I × Fin 4) where
  site p := (shifted P y p.1,p.2)
  measurable k := by
    simp only [Prod.ext_iff]
    exact (shifted_meas P y k.1).prod (measurableSet_singleton k.2)

theorem site_mass (i : I × Fin 4) :
    (mesh P).r i ^2 = weight (spinVolume b) (sites P y) i := by
  have he : {x | (sites P y).site x=i} =
      {u | shifted P y u=i.1} ×ˢ ({i.2} : Set (Fin 4)) := by
    ext p
    simp [sites,Prod.ext_iff]
  rw [weight,he,spinVolume,measureReal_prod_prod,shifted_amount]
  simp [mesh,measureReal_def,amount]

def data (a : ℝ) : Matrix (I × Fin 4) (I × Fin 4) ℂ :=
  Matrix.of fun i j => endpointSpin b a e A (sample P y i.1) (sample P y j.1) (i.2,j.2)
def model (a m : ℝ) := weightedData (data P y e A a) m (mesh P).r

variable [Fintype I]
def step : SlabKernel.Bounded SpinPoint :=
  sampled (sites P y) (data P y e A a) (endpoint_entry_bound b ha).choose_spec.1
    (fun i j => (endpoint_entry_bound b ha).choose_spec.2 e A _ _ i.2 j.2)

theorem step_value (x z : SpinPoint) :
    (step P y ha e A).val x z = endpointSpin b a e A
      (sample P y (shifted P y x.1)) (sample P y (shifted P y z.1)) (x.2,z.2) := rfl

end UV.SlabPhoton.Periodic

end

/-! Smooth periodic backgrounds use the same slab determinant and massive hopping as the source. The finite-volume weight is uniformly bounded for all real backgrounds. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.RelativeSoft UV.HeatLinkDeterminant UV.CellSpectrum UV.BoundedHop
open scoped ContDiff
structure Connection (b : Frame) extends UV.BoundedHop.Field where
  smooth : ContDiff ℝ ∞ A
  periodic : LatticePeriodic b A

variable {b : Frame} {a : ℝ} (ha : 0<a) (e m : ℝ)
def position (b : Frame) := ChordFrame.ofBasis b
def weightAt (F : Connection b) := scalarDet (position b) ha F.toField m e
def logAt (F : Connection b) := Real.log (weightAt ha e m F)
def maxWeight (b : Frame) := Real.exp ((‖(m:ℂ)⁻¹‖ * (endpoint_entry_bound b ha).choose *
  (chiralVolume b).real univ)^2)

theorem weight_interval (F : Connection b) :
    1 ≤ weightAt ha e m F ∧ weightAt ha e m F ≤ maxWeight ha m b := by
  let K := chiralKernel false b ha e m F.ha
  let d := spinBasis (position b) 2
  let v := fun i => SlabKernel.operator (chiralVolume b) K (d i)
  have hs := SlabKernel.operator_square_columns (chiralVolume b) K d
  obtain ⟨_,hl,hu⟩ := chiral_vacuum_bounds v hs
  refine ⟨hl,hu.trans (Real.exp_le_exp.mpr ?_)⟩
  have h := table_bound (chiralVolume b) d K
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [table_sq] at h'
  exact h'

theorem weight_pos (F : Connection b) : 0<weightAt ha e m F :=
  lt_of_lt_of_le zero_lt_one (weight_interval ha e m F).1

theorem exact_weight (F : Connection b) :
    (weightAt ha e m F:ℂ) = UV.WilsonCharge.restoredHS
      (jetTable b ha F.toField (blockBasis (position b)) m 0 e) :=
  scalarDet_eq (position b) ha F.toField m F.smooth F.periodic e

end UV.SlabPhoton.Periodic

end

/-! The actual periodic kernel has zero diagonal in every spin basis column on every shifted mesh. All spin slots and winding images are retained. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.CellSpectrum UV.FurtherCurvatureShell Cells UV.WilsonCharge UV.BoundedHop
open scoped ComplexInnerProductSpace
variable {I : Type} [Fintype I] {b : Frame} {ε a : ℝ} (P : Partition b ε I)
    (y : V) (ha : 0<a) (e m : ℝ) (F : Connection b)

theorem step_same (p q : V) (i : Fin 4) : (step P y ha e F.A).val (p,i) (q,i) = 0 := by
  rw [step_value]
  have he : ∀ i, ∃ u j,spinSlot u j=i := by decide
  obtain ⟨u,j,rfl⟩ := he i
  exact endpoint_same b ha e F.A _ _ u j j

theorem step_zero (k : HalfIndex ⊕ HalfIndex) :
    inner ℂ (blockBasis (position b) k) (SlabKernel.operator (spinVolume b)
      (step P y ha e F.A) (blockBasis (position b) k))=0 := by
  let D := position b
  let i := (blockOrder k).1
  let L := scalarKernel D ha e F.ha i i
  have hh (p q : V) : (step P y ha e F.A).val (p,i) (q,i) = (0:ℂ) * L.val p q := by
    rw [zero_mul,step_same]
  rw [block_vector,spinVector,inject_inner]
  have he := component D _ L i i 0 hh (cellBasis D (blockOrder k).2)
  rw [zero_smul] at he
  exact (congrArg (fun v => inner ℂ (cellBasis D (blockOrder k).2) v) he).trans (inner_zero_right _)

theorem step_det [DecidableEq I] :
    restoredHS (traceData (spinVolume b) m (blockBasis (position b)) (step P y ha e F.A)) =
    (1+model P y e F.A a m).det :=
  determinant_step (spinVolume b) (sites P y) (data P y e F.A a) m (mesh P).r
    (blockBasis (position b)) (site_mass P y) (step P y ha e F.A) (fun _ _ => rfl)
    (step_zero P y ha e F)

end UV.SlabPhoton.Periodic

end

/-! At every fixed period the normalized finite determinant tends to the ordinary source determinant. The mesh shift may change with the direction, background and mesh. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.CellSpectrum UV.BoundedHop UV.WilsonCharge FiniteHop Cells
variable {b : Frame} {a : ℝ} (hb : Spaced b) (ha : 0<a)
    (e m : ℝ) (F : Connection b)
    {I : ℕ → Type} [∀ n,Fintype (I n)] {ε : ℕ → ℝ}
    (P : ∀ n,Partition b (ε n) (I n)) (hε : Tendsto ε atTop (𝓝 0))
    (y : ℕ → V)

include hb hε
theorem recover_kernel (c : ℝ) (hc : 0<c) :
    ∀ᶠ n in atTop, ∀ x z,‖(step (P n) (y n) ha e F.A).val x z -
      (UV.BoundedHop.kernel b ha F.toField 0 e).val x z‖≤c := by
  have h (i j : Fin 4) : ∀ᶠ n in atTop,∀ p q : V × V,dist p q ≤ ε n →
      dist (endpointSpin b a e F.A p.1 p.2 (i,j))
        (endpointSpin b a e F.A q.1 q.2 (i,j)) < c := by
    obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuous_iff.mp
      (uniform_entry hb ha e F.ha F.periodic i j) c hc
    filter_upwards [hε.eventually (gt_mem_nhds hd)] with n hn
    exact fun p q hp => hh (hp.trans_lt hn)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (h i))] with n hn
  intro x z
  obtain ⟨u,hu⟩ := sample_near (P n) (y n) x.1
  obtain ⟨v,hv⟩ := sample_near (P n) (y n) z.1
  have H := hn x.2 z.2 ((u:V)+x.1,(v:V)+z.1)
    (sample (P n) (y n) (shifted (P n) (y n) x.1),sample (P n) (y n) (shifted (P n) (y n) z.1))
    (show max _ _ ≤ ε n from max_le hu hv)
  dsimp only at H
  rw [cell_rebase F.periodic ha e,dist_comm,dist_eq_norm] at H
  rw [step_value]
  simp only [UV.BoundedHop.kernel,entry_zero b ha]
  exact H.le

variable [∀ n,DecidableEq (I n)]

theorem recover_det :
    Tendsto (fun n => (1+model (P n) (y n) e F.A a m).det)
      atTop (𝓝 (weightAt ha e m F:ℂ)) := by
  simp_rw [←step_det _ _ ha e m F,exact_weight ha e m F]
  exact restored_limit (spinVolume b) m (blockBasis (position b)) _ _
    (recover_kernel hb ha e F P hε y)

theorem recover_log :
    Tendsto (fun n => radial (model (P n) (y n) e F.A a m) 1)
      atTop (𝓝 (logAt ha e m F)) := by
  have h := (recover_det hb ha e m F P hε y).norm
  rw [Complex.norm_real,Real.norm_of_nonneg (weight_pos ha e m F).le] at h
  simpa only [radial,compressedPencil,Complex.ofReal_one,one_smul,logAt] using
    h.log (weight_pos ha e m F).ne'

end UV.SlabPhoton.Periodic

end

/-! All matrix envelopes and exponents depend on the width and mass alone. The Wilson phase has norm one at every real charge. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Cells FiniteHop
open scoped ComplexConjugate
variable {I : Type} {b : Frame} {ε a m : ℝ} (P : Partition b ε I)
    (y : V) (ha : 0<a) (e : ℝ) (hm : 0<m) (F : Connection b)
def chooseRates (a : ℝ) (hm : 0<m) : Rates := by
  let t := pixels a/m
  let K := 4*spreadCost 1
  have ht : 0≤t := div_nonneg (pixels_nonneg _) hm.le
  have hk : 0≤K := mul_nonneg (by norm_num) (spreadCost_nn _)
  have h := exists_rate ht hk
  exact ⟨t,K,scaleRate t K,4*spreadCost (scaleRate t K/2),ht,hk,h.1,h.2.1,h.2.2,
    mul_nonneg (by norm_num) (spreadCost_nn _)⟩

def factor (m : ℝ) (i j : I × Fin 4) := (mesh P).r i*(mesh P).r j/m
include hm in
theorem factor_pos (i j : I × Fin 4) : 0≤factor P m i j :=
  div_nonneg (mul_nonneg ((mesh P).r0 _) ((mesh P).r0 _)) hm.le

theorem model_entry (m : ℝ) (i j : I × Fin 4) :
    model P y e F.A a m i j = (factor P m i j:ℂ)* endpointSpin b a e F.A
      (sample P y i.1) (sample P y j.1) (i.2,j.2) := by
  simp only [model,weightedData,data,Matrix.of_apply,factor,Complex.ofReal_inv,
    Complex.ofReal_mul,div_eq_mul_inv]

include ha
theorem weighted_lifts (hb : Spaced b) (i j : I × Fin 4) :
    factor P m i j * (∑' w : Net b,liftSize a (path (P.pt i.1) (P.pt j.1) w)) ≤
      bare (chooseRates a hm) (mesh P) i j := by
  apply (mul_le_mul_of_nonneg_left (folded hb ha _ _) (factor_pos P hm i j)).trans_eq
  change _ = pixels a / m * ((mesh P).r i*(mesh P).r j*Real.exp (-3*sep b (P.pt i.1) (P.pt j.1)))
  unfold factor
  ring

theorem sized (hb : Spaced b) :
    Sized (chooseRates a hm) (mesh P) (model P y e F.A a m) := by
  constructor
  · intro i j
    rw [model_entry P y e F,model_entry P y e F,map_mul,Complex.conj_ofReal,
      endpoint_skew F.periodic ha,factor,factor,mul_comm ((mesh P).r j),mul_neg]
  intro i j
  rw [model_entry P y e F,norm_mul,Complex.norm_real,Real.norm_of_nonneg (factor_pos P hm i j)]
  apply le_trans _ (weighted_lifts P ha hm hb i j)
  apply mul_le_mul_of_nonneg_left _ (factor_pos P hm i j)
  rw [entry_sum b ha,sample,sample,add_sub_add_right_eq_sub]
  have hh := lift_sum b ha (P.pt j.1-P.pt i.1)
  have hs := hh.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun w : Net b => lift_entry_le ha e F.A (P.pt i.1+y) (path (P.pt i.1) (P.pt j.1) w) i.2 j.2)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun _ => lift_entry_le ha ..) hh)

end UV.SlabPhoton.Periodic

end

/-! The root gauge is a smooth periodic replacement for a linear primitive. It removes constant slopes locally while respecting the holonomy of winding links. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Real
variable {R : ℝ} (hr : 0<R)

theorem cos_distance (x : ℝ) : |cos x-1| ≤ |x| := by
  have h (t : ℝ) : HasDerivAt (fun u => cos (u*x)) (-sin (t*x)*(1*x)) t :=
    ((hasDerivAt_id' t).mul_const x).cos
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=fun t => cos (t*x)) (f':=fun t => -sin (t*x)*(1*x))
    (C:=|x|) (fun t _ => (h t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs,abs_mul,abs_neg,one_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
  simpa only [zero_mul,one_mul,cos_zero,Real.norm_eq_abs] using hh

include hr
theorem component_price (d z : ℝ) :
    |z-(R*sin ((d+z)/R)-R*sin (d/R))| ≤ |z| *((|d|+|z|)/R) := by
  let f := fun t : ℝ => t*z-R*sin ((d+t*z)/R)
  let g := fun t : ℝ => z*(1-cos ((d+t*z)/R))
  have h (t : ℝ) : HasDerivAt f (g t) t := by
    have ht := (hasDerivAt_id' t).mul_const z
    have he := ht.sub ((((ht.const_add d).div_const R).sin).const_mul R)
    convert he using 1
    unfold g
    field_simp
  have hh : ‖f 1-f 0‖ ≤ |z| *((|d|+|z|)/R) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f':=g) (fun t _ => (h t).hasDerivWithinAt) ?_
    intro t ht
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_sub_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (cos_distance _).trans
    rw [abs_div,abs_of_pos hr]
    apply div_le_div_of_nonneg_right _ hr.le
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg ht.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) ht.2.le)
  rw [Real.norm_eq_abs] at hh
  convert hh using 2
  unfold f
  ring_nf

end UV.SlabPhoton.Periodic

end

/-! Spatial residual of the periodic primitive with component periods 2πR. The price is proportional to the true distance from the anchor and the lifted link length. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Real
variable {R : ℝ} (hr : 0<R)
def arm (R : ℝ) (x : V) : V := WithLp.toLp 2 (fun j => R*sin (x j/R))
def miss (R : ℝ) (x z : V) := z-(arm R (x+z)-arm R x)

include hr
theorem arm_period (w : Net (frame hr)) (x : V) : arm R ((w:V)+x)=arm R x := by
  ext j
  obtain ⟨n,hn⟩ := grid hr w j
  change R*sin (((w:V)+x) j/R)=R*sin (x j/R)
  rw [PiLp.add_apply,hn,
    show ((n:ℝ)*(2*π*R)+x j)/R=x j/R+n*(2*π) by field_simp;ring,
    sin_add_int_mul_two_pi]

theorem miss_norm (x z : V) : ‖miss R x z‖≤‖z‖*((‖x‖+‖z‖)/R) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h : ‖miss R x z j‖ ≤ ‖z j‖*((‖x j‖+‖z j‖)/R) :=
    component_price hr (x j) (z j)
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (PiLp.norm_apply_le x j) (PiLp.norm_apply_le z j)) hr.le) (norm_nonneg _))

end UV.SlabPhoton.Periodic

end

/-! A direct L² estimate for line sampling. The averaging law has total mass one and the second moment comparison is proved before exchanging the integrals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


def segmentLaw : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure segmentLaw := by
  constructor
  simp [segmentLaw,Real.volume_Ioc]

theorem segment_one : segmentLaw.real univ=1 := by simp [measureReal_def]

theorem bounded_int {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : AEStronglyMeasurable f μ) {B : ℝ} (h : ∀ y, |f y|≤B) :
    Integrable f μ :=
  (integrable_const B).mono' hf (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (h y))

theorem average_square {f : ℝ → ℝ} (hf : Integrable f segmentLaw)
    (hg : Integrable (fun t => f t^2) segmentLaw) :
    (∫ t,f t ∂segmentLaw)^2≤∫ t,f t^2 ∂segmentLaw := by
  let c := ∫ t,f t ∂segmentLaw
  have h := integral_mono ((hf.const_mul (2*c)).sub (integrable_const (c^2))) hg
    (show (fun t => 2*c*f t)-(fun _ => c^2) ≤ fun t => f t^2 from
      fun t => by simp only [Pi.sub_apply];nlinarith [sq_nonneg (c-f t)])
  simp only [Pi.sub_def,integral_sub (hf.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,segment_one,one_smul] at h
  change 2*c*c-c^2 ≤ _ at h
  exact le_trans (show c^2≤2*c*c-c^2 by linarith) h

theorem segment_bound {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (f : Y → ℝ → ℝ) (hm : Measurable (Function.uncurry f))
    {B C : ℝ} (hb : ∀ y t, |f y t|≤B)
    (hc : ∀ t ∈ Ioc (0:ℝ) 1,(∫ y,f y t^2 ∂μ)≤C) :
    Integrable (fun y => (∫ t,f y t ∂segmentLaw)^2) μ ∧
      (∫ y,(∫ t,f y t ∂segmentLaw)^2 ∂μ)≤C := by
  have h (y t) : |f y t^2|≤B^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb y t) _
  have hi : Integrable (Function.uncurry (fun y t => f y t^2)) (μ.prod segmentLaw) :=
    bounded_int _ (hm.pow_const 2).aestronglyMeasurable (fun p => h p.1 p.2)
  have hj (y) : (∫ t,f y t ∂segmentLaw)^2 ≤ ∫ t,f y t^2 ∂segmentLaw := by
    have hx : Measurable (f y) := hm.comp (measurable_const.prodMk measurable_id)
    exact average_square (bounded_int _ hx.aestronglyMeasurable (hb y))
      (bounded_int _ (hx.pow_const 2).aestronglyMeasurable (h y))
  have hp : Integrable (fun y => (∫ t,f y t ∂segmentLaw)^2) μ :=
    hi.integral_prod_left.mono'
      (hm.stronglyMeasurable.integral_prod_right'.measurable.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hj y))
  refine ⟨hp,(integral_mono hp hi.integral_prod_left hj).trans ?_⟩
  change (∫ y, ∫ t,f y t^2 ∂segmentLaw ∂μ)≤C
  rw [integral_integral_swap hi]
  apply le_trans (integral_mono_ae hi.integral_prod_right (integrable_const C)
    ((ae_restrict_mem measurableSet_Ioc).mono hc))
  rw [integral_const,segment_one,one_smul]

end UV.SlabPhoton.Periodic

end

/-! Real slab directions are controlled in the physical L² measure. Translation of the fundamental cell does not change either quadratic bound. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {R : ℝ} {hr : 0<R} {b : Frame} {U : ℝ}

theorem invariant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : V → E) (hf : Continuous f)
    (hp : ∀ w : Net b,∀ x : V, f ((w:V)+x)=f x) (d : V) :
    (∫ x,f (x+d) ∂cellVolume b) = ∫ x,f x ∂cellVolume b := by
  have h (x : V) : f (ZSpan.fract b (x+d))=f (x+d) := by
    rw [←select_image,hp]
  simp_rw [← h]
  rw [←integral_map (roll b d).measurable.aemeasurable hf.aestronglyMeasurable,
    (roll b d).map_eq]

def diff (B : V → V) (x d : V) := B (x+d)-B x
structure Controlled (B : Connection (frame hr)) (U : ℝ) : Prop where
  nonneg : 0≤U
  base : (∫ x,‖B.A x‖^2 ∂cellVolume (frame hr))≤R^2*U
  move : ∀ d,(∫ x,‖diff B.A x d‖^2 ∂cellVolume (frame hr))≤‖d‖^2*U

variable {B : Connection (frame hr)} (hB : Controlled B U)

theorem diff_bound (F : Connection b) (x d : V) : ‖diff F.A x d‖≤2*F.M :=
  (norm_sub_le ..).trans ((add_le_add (F.hb _) (F.hb _)).trans_eq (two_mul _).symm)

theorem base_int (F : Connection b) (d : V) :
    Integrable (fun x => ‖F.A (x+d)‖^2) (cellVolume b) := by
  apply bounded_int _ ((F.ha.comp (continuous_id.add continuous_const)).norm.pow 2).aestronglyMeasurable
    (B:=F.M^2)
  intro x
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (F.hb _) _

theorem diff_int (F : Connection b) (o d : V) :
    Integrable (fun x => ‖diff F.A (x+o) d‖^2) (cellVolume b) := by
  have hc := F.ha
  refine bounded_int _ (B:=(2*F.M)^2) (by unfold diff;fun_prop) ?_
  intro x
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (diff_bound ..) _

include hB

theorem control_at (o : V) : (∫ x,‖B.A (x+o)‖^2 ∂cellVolume (frame hr)) ≤ R^2*U :=
  le_trans (invariant (b:=frame hr) (fun x => ‖B.A x‖^2) (B.ha.norm.pow _)
    (fun w x => by simp only [B.periodic w]) o).le hB.base

theorem control_diff (o d : V) :
    (∫ x,‖diff B.A (x+o) d‖^2 ∂cellVolume (frame hr)) ≤ ‖d‖^2*U := by
  have hc := B.ha
  apply le_trans _ (hB.move d)
  exact (invariant (b:=frame hr) (fun x => ‖diff B.A x d‖^2) (by unfold diff;fun_prop)
    (fun w x => by simp only [diff,add_assoc (w:V) x,B.periodic w]) o).le

end UV.SlabPhoton.Periodic

end

/-! The real sampled line after subtracting the field at its root. The displacement to the beginning of the link can be any periodic representative. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {R : ℝ} {hr : 0<R} {b : Frame} {U : ℝ}

def slope (B : V → V) (o d z y : V) (t : ℝ) := ⟪z,diff B (y+o) (d+t • z)⟫
def residual (B : V → V) (o d z y : V) := ∫ t,slope B o d z y t ∂segmentLaw

theorem slope_cont (F : Connection b) (o d z : V) :
    Continuous (Function.uncurry (slope F.A o d z)) := by
  have h := F.ha
  unfold Function.uncurry slope diff
  fun_prop

theorem slope_bound (F : Connection b) (o d z y : V) (t : ℝ) :
    |slope F.A o d z y t| ≤ ‖z‖*(2*F.M) :=
  (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    (diff_bound F _ _) (norm_nonneg _))

theorem short_step (d z : V) {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    ‖d+t • z‖≤‖d‖+‖z‖ := by
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)

variable {B : Connection (frame hr)} (hB : Controlled B U)
include hB
theorem slope_price (o d z : V) {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    (∫ y,slope B.A o d z y t^2 ∂cellVolume (frame hr)) ≤
      ‖z‖^2*((‖d‖+‖z‖)^2*U) := by
  have hi : Integrable (fun y => slope B.A o d z y t^2) (cellVolume (frame hr)) := by
    have hc : Continuous (fun y => slope B.A o d z y t) :=
      (slope_cont B o d z).comp (continuous_id.prodMk continuous_const)
    apply bounded_int _ (hc.pow 2).aestronglyMeasurable (B:=(‖z‖*(2*B.M))^2)
    intro y
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (slope_bound ..) _
  apply le_trans _ (mul_le_mul_of_nonneg_left ((control_diff hB o (d+t • z)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (short_step d z ht) 2)
      hB.nonneg)) (sq_nonneg ‖z‖))
  rw [←integral_const_mul]
  apply integral_mono hi ((diff_int B o (d+t • z)).const_mul _)
  intro y
  dsimp only
  rw [←mul_pow,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) _

theorem residual_price (o d z : V) :
    Integrable (fun y => residual B.A o d z y^2) (cellVolume (frame hr)) ∧
    (∫ y,residual B.A o d z y^2 ∂cellVolume (frame hr)) ≤ ‖z‖^2*((‖d‖+‖z‖)^2*U) :=
  segment_bound _ _ (slope_cont B o d z).measurable (slope_bound B o d z)
    (fun _ ht => slope_price hB o d z ht)

end UV.SlabPhoton.Periodic

end

/-! Exact marked Wilson phase. The periodic coboundary keeps every lattice image and leaves the trace invariant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.RelativeSoft.Chord
variable {R : ℝ} {hr : 0<R} {B : Connection (frame hr)}

def anchor (R : ℝ) (B : V → V) (o x y : V) := ⟪arm R (x-o),B (y+o)⟫
def link (R : ℝ) (B : V → V) (o x u z y : V) :=
  line B (x+y) z + (anchor R B o x y-anchor R B o u y)

def offset (R : ℝ) (B : V → V) (o d z y : V) :=
  ⟪miss R d z,B (y+o)⟫

theorem link_cont (B : Connection (frame hr)) (o x u z : V) :
    Continuous (link R B.A o x u z) := by
  have h := B.ha
  have hc : Continuous (fun y => line B.A (x+y) z) := by
    unfold line
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop
  unfold link anchor
  fun_prop

theorem residual_eq (B : Connection (frame hr)) (o x z y : V)
    (w : Net (frame hr)) :
    residual B.A o ((w:V)+(x-o)) z y = line B.A (x+y) z - ⟪z,B.A (y+o)⟫ := by
  have h (t : ℝ) : slope B.A o ((w:V)+(x-o)) z y t =
      ⟪z,B.A (x+y+t • z)⟫ - ⟪z,B.A (y+o)⟫ := by
    rw [slope,diff,show y+o+(w+(x-o)+t • z)=(w:V)+(x+y+t • z) by abel,
      B.periodic w,inner_sub_right]
  have hc := B.ha
  have ht : Continuous (fun t : ℝ => ⟪z,B.A (x+y+t • z)⟫) := by fun_prop
  have hi : Integrable (fun t : ℝ => ⟪z,B.A (x+y+t • z)⟫) segmentLaw :=
    ht.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [residual,line,intervalIntegral.integral_of_le zero_le_one]
  simp_rw [h]
  rw [integral_sub hi (integrable_const _),integral_const,segment_one,one_smul]
  rfl

theorem link_formula (B : Connection (frame hr)) (o x u y : V) (w v : Net (frame hr)) :
    link R B.A o x u (path x u v) y =
      residual B.A o (path o x w) (path x u v) y + offset R B.A o (path o x w) (path x u v) y := by
  have he : path o x w + path x u v=((w+v:Net (frame hr)):V)+(u-o) := by
    rw [path,path,Submodule.coe_add]
    abel
  rw [link,offset,miss,he,arm_period hr]
  unfold path
  rw [arm_period hr,residual_eq,inner_sub_left,inner_sub_left,anchor,anchor]
  ring

end UV.SlabPhoton.Periodic

end

/-! The exact winding mark has a volume independent integrated square after subtracting the periodic root gauge. Its constant term is paid for by the first nonzero Maxwell mode. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {R U : ℝ} {hr : 0<R} {B : Connection (frame hr)} (hB : Controlled B U)

theorem offset_point (B : Connection (frame hr)) (o d z y : V) :
    offset R B.A o d z y ^2 ≤ ‖miss R d z‖^2*‖B.A (y+o)‖^2 := by
  rw [←mul_pow,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) 2

include hB
theorem offset_price (o d z : V) :
    Integrable (fun y => offset R B.A o d z y^2) (cellVolume (frame hr)) ∧
    (∫ y,offset R B.A o d z y^2 ∂cellVolume (frame hr)) ≤ ‖z‖^2*((‖d‖+‖z‖)^2*U) := by
  have hi := (base_int B o).const_mul (‖miss R d z‖^2)
  have hc := B.ha
  have hg : Integrable (fun y => offset R B.A o d z y^2) (cellVolume (frame hr)) :=
    hi.mono' (by unfold offset;fun_prop)
      (ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (offset_point ..))
  refine ⟨hg,(integral_mono hg hi (offset_point B o d z)).trans ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (miss_norm hr d z) 2)
    (control_at hB o) (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).trans_eq
  field_simp

theorem mark_price (o x u : V) (v : Net (frame hr)) :
    let z := path x u v
    let f := fun y => link R B.A o x u z y ^2
    Integrable f (cellVolume (frame hr)) ∧
      (∫ y,f y ∂cellVolume (frame hr))≤
        8*U*(‖z‖^2*sep (frame hr) o x^2+‖z‖^4) := by
  intro z f
  obtain ⟨w,hw⟩ := short (frame hr) o x
  let d := path o x w
  let α := residual B.A o d z
  let β := offset R B.A o d z
  obtain ⟨h₁,h₂⟩ := residual_price hB o d z
  obtain ⟨h₃,h₄⟩ := offset_price hB o d z
  have h (y) : f y≤ 2*(α y^2+β y^2) := by
    unfold f z
    rw [link_formula B o x u y w v]
    change (α y+β y)^2 ≤ _
    nlinarith [sq_nonneg (α y-β y)]
  have hi := (h₁.add h₃).const_mul 2
  have hf : Integrable f (cellVolume (frame hr)) :=
    hi.mono' ((link_cont B o x u z).pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (h y))
  refine ⟨hf,(integral_mono hf hi h).trans ?_⟩
  simp only [Pi.add_def,integral_const_mul,integral_add h₁ h₃]
  rw [hw]
  change _ ≤ 8*U*(‖z‖^2*‖d‖^2+‖z‖^4)
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ‖z‖) hB.nonneg)
    (sq_nonneg (‖d‖-‖z‖))]

end UV.SlabPhoton.Periodic

end

/-! Exact finite Wilson differences at arbitrary phase. The symmetric difference gains two marks without any small phase assumption. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


def unit (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
theorem unit_size (x : ℝ) : ‖unit x‖=1 := Complex.norm_exp_ofReal_mul_I x
theorem unit_add (x y : ℝ) : unit (x+y)=unit x*unit y := by
  rw [unit,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem unit_lip (x : ℝ) : ‖unit x-1‖≤|x| := by
  let z := (x:ℂ)*Complex.I
  let f (t : ℝ) := Complex.exp ((t:ℂ)*z)
  have h (t : ℝ) : HasDerivAt f (f t*(1*z)) t :=
    ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const z).cexp
  have hs (t : ℝ) : ‖f t‖=1 := by
    unfold f
    rw [show (t:ℂ)*z=((t*x:ℝ):ℂ)*Complex.I by simp [z,mul_assoc]]
    exact unit_size _
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' (f:=f)
    (f':=fun t => f t*(1*z)) (C:=|x|) (fun t _ => (h t).hasDerivWithinAt)
    (fun t _ => by simp [hs,z])
  simpa [f,z,unit] using hh

theorem unit_second (x : ℝ) : ‖(unit x-1)+(unit (-x)-1)‖≤x^2 := by
  have he : unit x * unit (-x)=1 := by rw [←unit_add,add_neg_cancel];simp [unit]
  have h : (unit x-1)+(unit (-x)-1) = -((unit x-1)*(unit (-x)-1)) := by
    linear_combination he
  rw [h,norm_neg,norm_mul]
  apply (mul_le_mul (unit_lip _) (unit_lip _) (norm_nonneg _) (abs_nonneg _)).trans_eq
  rw [abs_neg,←pow_two,sq_abs]

end UV.SlabPhoton.Periodic

end

/-! Cauchy–Schwarz at a single link pays only the phase square. The two marked lines in the resolvent need no independence assumption. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {W : Type} {k : W → ℝ} {f : W → ℂ} {J : W → ℝ} 
    (hn : ∀ w,0≤k w) (hb : ∀ w,‖f w‖≤k w)

include hn hb
theorem difference_aux {g : W → ℂ} (hg : ∀ w,‖g w-1‖≤|J w|) (s : Finset W) :
    ‖(∑ w∈s,g w*f w) - (∑ w∈s,f w)‖^2 ≤ (∑ w∈s,k w)*(∑ w∈s,k w*J w^2) := by
  apply le_trans _ (Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r:=fun w => k w*|J w|) (fun w _ => hn w)
    (fun w _ => mul_nonneg (hn w) (sq_nonneg _))
    (fun w _ => by rw [mul_pow,sq_abs];ring))
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro w _
  rw [show g w*f w-f w=(g w-1)*f w by ring,norm_mul,mul_comm]
  exact mul_le_mul (hb w) (hg w) (norm_nonneg _) (hn w)

theorem combined_aux (J : W → ℝ) (s : Finset W) :
    ‖((∑ w∈s,unit (J w)*f w) - (∑ w∈s,f w))+
      ((∑ w∈s,unit (-J w)*f w) - (∑ w∈s,f w))‖ ≤ ∑ w∈s,k w*J w^2 := by
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro w _
  rw [show unit (J w)*f w-f w+(unit (-J w)*f w-f w)=
    f w*((unit (J w)-1)+(unit (-J w)-1)) by ring,norm_mul]
  exact mul_le_mul (hb w) (unit_second _) (norm_nonneg _) (hn w)

theorem winding_bounds {A B C : ℂ} (hk : Summable k) (hj : Summable (fun w => k w*J w^2))
    (ha : HasSum f A) (hp : HasSum (fun w => unit (J w)*f w) B)
    (hm : HasSum (fun w => unit (-J w)*f w) C) :
    let D := ∑' w,k w
    let L := ∑' w,k w*J w^2
    ‖B-A‖^2 ≤ D*L ∧ ‖C-A‖^2 ≤ D*L ∧ ‖(B-A)+(C-A)‖≤L := by
  intro D L
  have hu := Tendsto.mul hk.hasSum hj.hasSum
  have ht := Tendsto.sub hp ha
  have hs := Tendsto.sub hm ha
  exact ⟨le_of_tendsto_of_tendsto' (ht.norm.pow 2) hu
      (difference_aux (J:=J) hn hb (fun w => unit_lip (J w))),
    le_of_tendsto_of_tendsto' (hs.norm.pow 2) hu (difference_aux (J:=J) hn hb
      (fun w => (unit_lip (-J w)).trans_eq (abs_neg _))),
    le_of_tendsto_of_tendsto' (ht.add hs).norm hj.hasSum (combined_aux hn hb J)⟩

end UV.SlabPhoton.Periodic

end

/-! The full marked winding sum exists at every shift. The rough bound involving the background amplitude is used only to justify summation and integration on a fixed torus. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.BoundedHop UV.RelativeSoft.Chord
variable {R a : ℝ} {hr : 0<R} (B : Connection (frame hr)) (e : ℝ) (o x u : V)

def price (a : ℝ) (v : Net (frame hr)) (y : V) :=
  liftSize a (path x u v) * (e*link R B.A o x u (path x u v) y)^2

def toll (a : ℝ) (y : V) := ∑' v,price B e o x u a v y

theorem price_nn (v : Net (frame hr)) (y : V) : 0≤price B e o x u a v y :=
  mul_nonneg (lift_nn ..) (sq_nonneg _)

def armLimit (R : ℝ) (o x u : V) := ‖arm R (x-o)‖+‖arm R (u-o)‖

theorem link_size (z y : V) :
    |link R B.A o x u z y| ≤ B.M*‖z‖+B.M*armLimit R o x u := by
  have h (p : V) : |anchor R B.A o p y| ≤ ‖arm R (p-o)‖*B.M :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (B.hb _) (norm_nonneg _))
  apply (abs_add_le ..).trans
  refine add_le_add (line_size B.hb (x+y) z) ?_
  apply (abs_sub ..).trans
  exact (add_le_add (h x) (h u)).trans_eq (by unfold armLimit;ring)

theorem link_series (hb : Spaced (frame hr)) (ha : 0<a) :
    ∃ g : Net (frame hr) → ℝ,Summable g ∧
      ∀ v y,‖price B e o x u a v y‖≤g v := by
  let D := armLimit R o x u
  let K := fun v : Net (frame hr) => liftSize a (path x u v)
  let C := 2*e^2*B.M^2
  have ht : Summable K := lift_sum _ ha (u-x)
  have h := ((folded_moment hb ha x u 2).1.add (ht.mul_left (D^2))).mul_left C
  refine ⟨_,h,?_⟩
  intro v y
  let z := path x u v
  rw [Real.norm_of_nonneg (price_nn ..)]
  have hh : link R B.A o x u z y ^ 2 ≤ 2*B.M^2*(‖z‖^2+D^2) := by
    rw [←sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (link_size B o x u z y) 2).trans ?_
    change (B.M*‖z‖+B.M*D)^2 ≤ _
    nlinarith [sq_nonneg (B.M*(‖z‖-D))]
  change K v * (e*link R B.A o x u z y)^2 ≤ C * (‖z‖^2*K v+D^2*K v)
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sq_nonneg e))
    (show 0≤K v from lift_nn ..)).trans_eq
  unfold C;ring

theorem price_sum (hb : Spaced (frame hr)) (ha : 0<a) (y : V) :
    Summable (fun v => price B e o x u a v y) := by
  obtain ⟨g,hg,h⟩ := link_series B e o x u hb ha
  exact hg.of_norm_bounded (fun v => h v y)

theorem toll_int (hb : Spaced (frame hr)) (ha : 0<a) :
    Integrable (toll B e o x u a) (cellVolume (frame hr)) := by
  obtain ⟨g,hg,h⟩ := link_series B e o x u hb ha
  have hc (v) : Continuous (price B e o x u a v) :=
    continuous_const.mul ((continuous_const.mul (link_cont B o x u _)).pow 2)
  have ht : Continuous (toll B e o x u a) := continuous_tsum hc hg h
  apply bounded_int _ ht.aestronglyMeasurable (B:=∑' v,g v)
  intro y
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (price_sum B e o x u hb ha y).norm).trans
    ((price_sum B e o x u hb ha y).norm.tsum_le_tsum (fun v => h v y) hg)

end UV.SlabPhoton.Periodic

end

/-! After averaging, the winding cost uses only the quadratic input, the physical width and the periodic separation from the root. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.BoundedHop
variable {R a U : ℝ} {hr : 0<R} {B : Connection (frame hr)}
    (hB : Controlled B U) (e : ℝ) (o x u : V)

def expense (a : ℝ) (n : ℕ) := liftCost a n*pixels (2*a)
theorem expense_nn (a : ℝ) (n : ℕ) : 0≤expense a n :=
  mul_nonneg (lift_cost_pos ..) (pixels_nonneg _)

def meter (b : Frame) (a : ℝ) (o x u : V) (v : Net b) :=
  (‖path x u v‖^2*liftSize a (path x u v))*sep b o x^2+
  ‖path x u v‖^4*liftSize a (path x u v)

theorem meter_sum {b : Frame} (hb : Spaced b) (ha : 0<a) :
    Summable (meter b a o x u) ∧
    (∑' v,meter b a o x u v) ≤ expense a 2*sep b o x^2 + expense a 4 := by
  obtain ⟨hs,hu⟩ := folded_moment hb ha x u 2
  obtain ⟨ht,hv⟩ := folded_moment hb ha x u 4
  refine ⟨(hs.mul_right _).add ht,?_⟩
  unfold meter
  rw [(hs.mul_right _).tsum_add ht,tsum_mul_right]
  exact add_le_add (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) hv

include hB
theorem mark_integral (a : ℝ) (v : Net (frame hr)) :
    Integrable (price B e o x u a v) (cellVolume (frame hr)) ∧
    (∫ y,price B e o x u a v y ∂cellVolume (frame hr)) ≤
      8*e^2*U*meter (frame hr) a o x u v := by
  obtain ⟨hi,hh⟩ := mark_price hB o x u v
  have he : price B e o x u a v = fun y =>
      liftSize a (path x u v)*(e^2*link R B.A o x u (path x u v) y^2) := by
    funext y;rw [price,mul_pow]
  rw [he]
  refine ⟨(hi.const_mul (e^2)).const_mul (liftSize a (path x u v)),?_⟩
  rw [integral_const_mul,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    (lift_nn a (path x u v))).trans_eq
  unfold meter;ring

theorem toll_price (hb : Spaced (frame hr)) (ha : 0<a) :
    (∫ y,toll B e o x u a y ∂cellVolume (frame hr)) ≤
      8*e^2*U*(expense a 2*sep (frame hr) o x^2+expense a 4) := by
  let μ := cellVolume (frame hr)
  let f := price B e o x u a
  have hi : ∀ v,Integrable (f v) μ := fun v => (mark_integral hB e o x u a v).1
  obtain ⟨hs,hv⟩ := meter_sum o x u hb ha
  have hm := hs.mul_left (8*e^2*U)
  have ht : Summable (fun v => ∫ y,f v y ∂μ) :=
    hm.of_nonneg_of_le (fun v => integral_nonneg fun y => price_nn ..)
      (fun v => (mark_integral hB e o x u a v).2)
  have hu : Summable (fun v => ∫ y,‖f v y‖ ∂μ) := by
    simp only [f,Real.norm_of_nonneg (price_nn ..)]
    exact ht
  unfold toll
  rw [←integral_tsum_of_summable_integral_norm hi hu]
  apply (ht.tsum_le_tsum (fun v => (mark_integral hB e o x u a v).2) hm).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hv (mul_nonneg (by positivity) hB.nonneg)

end UV.SlabPhoton.Periodic

end

/-! Exponential endpoint weights absorb the squared distance from a root. The final coefficient is independent of R and all quadrature choices. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open FiniteHop Real
variable {R a m U : ℝ} {hr : 0<R} {B : Connection (frame hr)} {I : Type} {ε : ℝ}
  (P : Partition (frame hr) ε I) (hm : 0<m) (e : ℝ)
def fees (P : Partition (frame hr) ε I) (B : Connection (frame hr)) (a m e : ℝ)
    (o : I × Fin 4) (y : V) : Table (I × Fin 4) :=
  Matrix.of fun i j => factor P m i j * toll B e (P.pt o.1) (P.pt i.1) (P.pt j.1) a y
def allowance (a s : ℝ) := expense a 2*(2/s^2) + expense a 4
def budgetConstant (a : ℝ) (hm : 0<m) := (8/m)*allowance a ((chooseRates a hm).s/2)

theorem allowance_nn (a s : ℝ) : 0≤allowance a s :=
  add_nonneg (mul_nonneg (expense_nn ..) (by positivity)) (expense_nn ..)
theorem budget_nn (a : ℝ) : 0≤budgetConstant a hm :=
  mul_nonneg (by positivity) (allowance_nn ..)

theorem squared_price {s t : ℝ} (hs : 0<s) (ht : 0≤t) :
    t^2≤(2/s^2)*exp (s*t) := by
  have h := pow_div_factorial_le_exp (s*t) (mul_nonneg hs.le ht) 2
  norm_num [Nat.factorial] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith

theorem pair_price (a : ℝ) {s d f : ℝ} (hs : 0<s) (hd : 0≤d) (hf : 0≤f) :
    expense a 2*d^2 + expense a 4 ≤ allowance a s * exp (s*d) * exp (s*f) := by
  apply le_trans _ (le_mul_of_one_le_right
    (mul_nonneg (allowance_nn ..) (exp_pos _).le) (one_le_exp (by positivity)))
  rw [allowance,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (squared_price hs hd) (expense_nn ..))
    (le_mul_of_one_le_right (expense_nn ..) (one_le_exp (by positivity)))

theorem mark_budget (ha : 0<a) (hb : Spaced (frame hr)) (hB : Controlled B U)
    (o : I × Fin 4) :
    Budget (cellVolume (frame hr)) (mesh P) ((chooseRates a hm).s/2) o
      (budgetConstant a hm * e^2 * U) (fees P B a m e o) := by
  let M := mesh P
  refine ⟨mul_nonneg (mul_nonneg (budget_nn hm a) (sq_nonneg _)) hB.nonneg,?_,?_⟩
  · intro i j
    exact (toll_int B e _ _ _ hb ha).const_mul _
  intro i j
  simp only [fees,Matrix.of_apply,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left
    (toll_price hB e (P.pt o.1) (P.pt i.1) (P.pt j.1) hb ha) (factor_pos P hm i j)).trans
  have h := pair_price a (half_pos (chooseRates a hm).s0) (M.d0 o i) (M.d0 o j)
  have hu := hB.nonneg
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (show 0≤8*e^2*U by positivity)) (factor_pos P hm i j)).trans_eq
  unfold budgetConstant reach factor M
  ring

end UV.SlabPhoton.Periodic

end

/-! At a fixed root the same periodic twist acts on every winding. The Wilson increment has opposite signs in the two physical backgrounds. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.RelativeSoft.Chord
variable {b : Frame} {F G H B : Connection b}
def angle (e s : ℝ) := ((e*s:ℝ):ℂ)*Complex.I

theorem line_int (F : Connection b) (x z : V) :
    IntervalIntegrable (fun t => ⟪z,F.A (x+t • z)⟫) volume 0 1 := by
  have h := F.ha
  exact (show Continuous (fun t : ℝ => ⟪z,F.A (x+t • z)⟫) by fun_prop).intervalIntegrable _ _

theorem line_plus (hp : ∀ p,G.A p=F.A p+B.A p) (x z : V) :
    line G.A x z = line F.A x z + line B.A x z := by
  simp only [line,hp,inner_add_right]
  exact intervalIntegral.integral_add (line_int F x z) (line_int B x z)

theorem line_minus (hm : ∀ p,H.A p=F.A p-B.A p) (x z : V) :
    line H.A x z = line F.A x z - line B.A x z := by
  simp only [line,hm,inner_sub_right]
  exact intervalIntegral.integral_sub (line_int F x z) (line_int B x z)

def pivot (R e : ℝ) (B : V → V) (o x y : V) := angle e (anchor R B o x y)

theorem entry_plus (hp : ∀ p,G.A p=F.A p+B.A p) (R a e : ℝ)
    (o x u z y : V) (i j : Fin 4) :
    unit (e*link R B.A o x u z y)*liftedEntry a e F.A (x+y) z i j =
      Complex.exp (pivot R e B.A o x y-pivot R e B.A o u y) *
        liftedEntry a e G.A (x+y) z i j := by
  change Complex.exp (angle e (link R B.A o x u z y)) *
    (Complex.exp (angle e (line F.A (x+y) z))*_) =
    _ * (Complex.exp (angle e (line G.A (x+y) z))*_)
  rw [←mul_assoc,←Complex.exp_add,←mul_assoc,←Complex.exp_add,line_plus hp]
  congr 2
  simp only [pivot,angle,link,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub]
  ring

theorem entry_minus (hm : ∀ p,H.A p=F.A p-B.A p) (R a e : ℝ)
    (o x u z y : V) (i j : Fin 4) :
    unit (-(e*link R B.A o x u z y))*liftedEntry a e F.A (x+y) z i j =
      Complex.exp (-pivot R e B.A o x y - -pivot R e B.A o u y) *
        liftedEntry a e H.A (x+y) z i j := by
  change Complex.exp (((-(e*link R B.A o x u z y):ℝ):ℂ)*Complex.I) *
    (Complex.exp (angle e (line F.A (x+y) z))*_) =
    _ * (Complex.exp (angle e (line H.A (x+y) z))*_)
  rw [←mul_assoc,←Complex.exp_add,←mul_assoc,←Complex.exp_add,line_minus hm]
  congr 2
  simp only [pivot,angle,link,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_neg]
  ring

end UV.SlabPhoton.Periodic

end

/-! Both variations of a full periodic spin entry with arbitrary smooth background. In particular, the winding integral is never replaced by its zero image. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {R a : ℝ} {hr : 0<R} {F B G H : Connection (frame hr)}

theorem wound_estimate (hb : Spaced (frame hr)) (ha : 0<a)
    (hp : ∀ p,G.A p=F.A p+B.A p) (hm : ∀ p,H.A p=F.A p-B.A p)
    (e : ℝ) (o x u y : V) (i j : Fin 4) :
    let K := fun (A : V → V) => endpointSpin (frame hr) a e A (x+y) (u+y) (i,j)
    let p := fun r => pivot R e B.A o r y
    let L := ∑' w : Net (frame hr),liftSize a (path x u w)
    let D := toll B e o x u a y
    let P := Complex.exp (p x-p u)*K G.A-K F.A
    let N := Complex.exp (-p x - -p u)*K H.A-K F.A
    ‖P‖^2≤L*D ∧ ‖N‖^2≤L*D ∧ ‖P+N‖≤D := by
  intro K p L D P N
  let W := Net (frame hr)
  let f (A : V → V) (w : W) := liftedEntry a e A (x+y) (path x u w) i j
  let J (w : W) := e*link R B.A o x u (path x u w) y
  let k (w : W) := liftSize a (path x u w)
  have hf (A : V → V) : HasSum (f A) (K A) := by
    simpa only [f,K,path,add_sub_add_right_eq_sub] using
      endpoint_entry_limit (frame hr) ha e A (x+y) (u+y) i j
  have h₁ : HasSum (fun w => unit (J w)*f F.A w)
      (Complex.exp (p x-p u)*K G.A) := by
    simp only [J,f,entry_plus hp]
    exact (hf G.A).mul_left _
  have h₂ : HasSum (fun w => unit (-J w)*f F.A w)
      (Complex.exp (-p x - -p u)*K H.A) := by
    simp only [J,f,entry_minus hm]
    exact (hf H.A).mul_left _
  have h : Summable k := lift_sum _ ha (u-x)
  exact winding_bounds (k:=k) (J:=J) (f:=f F.A)
    (fun _ => lift_nn ..) (fun _ => lift_entry_le ha ..) h
    (price_sum B e o x u hb ha y) (hf F.A) h₁ h₂

theorem scale_estimate {L D Z r : ℝ} {P N : ℂ}
    (hr : 0≤r) (hd : 0≤D) (hl : r*L≤Z)
    (h : ‖P‖^2≤L*D ∧ ‖N‖^2≤L*D ∧ ‖P+N‖≤D) :
    ‖(r:ℂ)*P‖^2≤Z*(r*D) ∧ ‖(r:ℂ)*N‖^2≤Z*(r*D) ∧
      ‖(r:ℂ)*P+(r:ℂ)*N‖≤r*D := by
  have hh (x : ℂ) (hx : ‖x‖^2≤L*D) : ‖(r:ℂ)*x‖^2≤Z*(r*D) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_right hl (mul_nonneg hr hd))
    exact (mul_le_mul_of_nonneg_left hx (sq_nonneg r)).trans_eq (by ring)
  refine ⟨hh P h.1,hh N h.2.1,?_⟩
  rw [←mul_add,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left h.2.2 hr

end UV.SlabPhoton.Periodic

end

/-! Apply the diagonal gauge cancellation to the very same quadrature as the physical determinant. The single scalar shift controls the entire second difference. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open FiniteHop
open scoped ComplexConjugate
variable {R a m ε U : ℝ} {hr : 0<R} {F B G H : Connection (frame hr)}
    {I : Type} (P : Partition (frame hr) ε I)
    (hb : Spaced (frame hr)) (ha : 0<a) (hm : 0<m)
    (hp : ∀ p,G.A p=F.A p+B.A p) (hn : ∀ p,H.A p=F.A p-B.A p)
    (e : ℝ)
include hb ha hp hn

theorem model_anchor (y : V) (o : I × Fin 4) :
    Anchored (chooseRates a hm) (mesh P) (model P y e F.A a m)
      (model P y e G.A a m) (model P y e H.A a m) (fees P B a m e o y) := by
  let p (i : I × Fin 4) := pivot R e B.A (P.pt o.1) (P.pt i.1) y
  have hg : pureGauge p := by
    intro i
    simp [p,pivot,angle]
  let plus := twist p (model P y e G.A a m)-model P y e F.A a m
  let minus := twist (-p) (model P y e H.A a m)-model P y e F.A a m
  let K := bare (chooseRates a hm) (mesh P)
  let Q := fees P B a m e o y
  have h (i j) : ‖plus i j‖^2≤K i j*Q i j ∧ ‖minus i j‖^2≤K i j*Q i j ∧
      ‖plus i j+minus i j‖≤Q i j := by
    have hd : 0≤toll B e (P.pt o.1) (P.pt i.1) (P.pt j.1) a y :=
      tsum_nonneg (fun _ => price_nn ..)
    have hg := scale_estimate (factor_pos P hm i j) hd (weighted_lifts P ha hm hb i j)
      (wound_estimate hb ha hp hn e (P.pt o.1) (P.pt i.1) (P.pt j.1) y i.2 j.2)
    simp only [plus,minus,Matrix.sub_apply,twist_apply,Pi.neg_apply,
      model_entry P y e G,model_entry P y e H,model_entry P y e F]
    simpa only [K,Q,fees,Matrix.of_apply,sample,p,mul_sub,mul_left_comm (factor P m i j:ℂ)]
      using hg
  exact ⟨p,hg,fun i j => (h i j).1,fun i j => (h i j).2.1,fun i j => (h i j).2.2⟩

theorem selected [Fintype I] [DecidableEq I] (he : ε≤1) (hB : Controlled B U) :
    ∃ y, |radial (model P y e G.A a m) 1+radial (model P y e H.A a m) 1 -
      2*radial (model P y e F.A a m) 1| ≤
      4*rate (chooseRates a hm)*(budgetConstant a hm*e^2*U) := by
  exact shift_estimate (D:=chooseRates a hm) (cell_ne (frame hr))
    (mesh_row P (show (0:ℝ)<1 by norm_num) he) (mesh_row P (half_pos (chooseRates a hm).s0) he)
    (mesh_total P) (mark_budget P hm e ha hb hB)
    (fun y => ⟨sized P y ha e hm F hb,sized P y ha e hm G hb,
      sized P y ha e hm H hb,model_anchor P hb ha hm hp hn e y⟩)

end UV.SlabPhoton.Periodic

end

/-! An unexpanded real-charge estimate for every positive mass. All meshes and common shifts have disappeared from the statement. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open FiniteHop
variable {R a m U : ℝ} {hr : 0<R} {F B G H : Connection (frame hr)}

def fullConstant (a : ℝ) (hm : 0<m) := 4*rate (chooseRates a hm)*budgetConstant a hm
theorem full_nn (a : ℝ) (hm : 0<m) : 0≤fullConstant a hm :=
  mul_nonneg (mul_nonneg (by norm_num) (rate_nonneg _)) (budget_nn hm a)

theorem exact_second_difference (hR : 1≤R) (ha : 0<a) (hm : 0<m)
    (hp : ∀ p,G.A p=F.A p+B.A p) (hn : ∀ p,H.A p=F.A p-B.A p)
    (hB : Controlled B U) (e : ℝ) :
    |logAt ha e m G + logAt ha e m H - 2*logAt ha e m F| ≤ fullConstant a hm*e^2*U := by
  classical
  have hb := period_gap hr hR
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (n : ℕ) : ε n≤1 := by
    rw [show ε n=1/((n:ℝ)+1) from rfl,div_le_iff₀ (by positivity)]
    simp
  choose s hs using fun n => exists_partition (frame hr) (show 0<ε n by unfold ε; positivity)
  let P := fun n => Classical.choice (hs n)
  choose y hy using fun n => selected (P n) hb ha hm hp hn e (he n) hB
  have h (A : Connection (frame hr)) := recover_log hb ha e m A P hε y
  have ht := ((h G).add (h H)).sub ((h F).const_mul 2)
  exact (le_of_tendsto ht.abs (Eventually.of_forall hy)).trans_eq (by unfold fullConstant;ring)

end UV.SlabPhoton.Periodic

end

/-! The spatial period is 2πR. Pullback to the dimensionless Haar torus, including its normalization, is proved on the physical fundamental domain. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R : ℝ} (hr : 0<R)
def chart (R : ℝ) (x : V) := coverPoint (R⁻¹ • x)
def vol (hr : 0<R) := (cellVolume (frame hr)).real univ
theorem vol_pos : 0<vol hr := cell_pos (frame hr)

theorem chart_add (R : ℝ) (x y : V) : chart R (x+y)=chart R x+chart R y := by
  funext j
  simp only [chart,smul_add,coverPoint,PiLp.add_apply,AddCircle.coe_add,Pi.add_apply]

theorem chart_cont (R : ℝ) : Continuous (chart R) := by
  apply continuous_pi
  intro j
  apply (AddCircle.continuous_mk' (2*π)).comp
  change Continuous (fun x : V => (R⁻¹ • x) j)
  fun_prop

theorem chart_period (w : Net (frame hr)) (x : V) : chart R ((w:V)+x)=chart R x := by
  rw [chart_add]
  have he : chart R (w:V)=0 := by
    funext j
    obtain ⟨n,hn⟩ := grid hr w j
    change (((R⁻¹ • (w:V)) j:ℝ):AddCircle (2*π))=0
    rw [PiLp.smul_apply,smul_eq_mul,hn,
      show R⁻¹*((n:ℝ)*(2*π*R))=n • (2*π) by rw [zsmul_eq_mul];field_simp,
      AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero]
  rw [he,zero_add]

include hr in
theorem chart_onto (X : Torus) : ∃ x : V,chart R x=X := by
  have h (j : Fin 4) : ∃ r : ℝ,(r:AddCircle (2*π))=X j :=
    QuotientAddGroup.mk_surjective _
  choose r hr' using h
  refine ⟨R • (WithLp.toLp 2 r:V),?_⟩
  rw [chart,inv_smul_smul₀ hr.ne']
  exact funext hr'

end UV.SlabPhoton.Harmonics

end

/-! Averaging continuous observables on the physical cell equals Haar integration times the full physical volume. Character orthogonality therefore has exactly the needed normalization. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


local instance : Fact (0<(2:ℝ)*π) := ⟨by positivity⟩
variable {R : ℝ} (hr : 0<R)

theorem cell_haar (f : ContinuousField) :
    (∫ x, f (chart R x) ∂cellVolume (frame hr)) =
      vol hr * ∫ X,f X ∂normalizedTorusVolume := by
  let μ := cellVolume (frame hr)
  let ν := normalizedTorusVolume
  haveI : ν.IsAddLeftInvariant := by unfold ν normalizedTorusVolume;infer_instance
  have hp (X : Torus) : (∫ x,f (chart R x+X) ∂μ)=∫ x,f (chart R x) ∂μ := by
    obtain ⟨y,rfl⟩ := chart_onto hr X
    simp_rw [←chart_add]
    exact invariant (b:=frame hr) (fun x => f (chart R x)) (f.continuous.comp (chart_cont _))
      (fun w x => by simp only [chart_period hr]) y
  have hi : Integrable (Function.uncurry (fun x X => f (chart R x+X))) (μ.prod ν) := by
    have hc : Continuous (fun p : V × Torus => f (chart R p.1+p.2)) :=
      f.continuous.comp (((chart_cont _).comp continuous_fst).add continuous_snd)
    exact bounded_int _ hc.aestronglyMeasurable (B:=‖f‖) fun _ =>
      (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm _)
  have h := integral_integral_swap hi
  simp_rw [hp] at h
  have ha (x : V) : (∫ X,f (chart R x+X) ∂ν) = ∫ X,f X ∂ν :=
    integral_add_left_eq_self (μ:=ν) f _
  simp_rw [ha] at h
  rw [integral_const,integral_const,show ν.real univ=1 by simp [measureReal_def],one_smul,smul_eq_mul] at h
  exact h.symm

def shape (R : ℝ) (k : MeanZeroMode) (x : V) := realTorusMode k (chart R x)
theorem shape_cont (R : ℝ) (k : MeanZeroMode) : Continuous (shape R k) :=
  (realTorusMode k).continuous.comp (chart_cont R)
theorem shape_bound (R : ℝ) (k : MeanZeroMode) (x : V) : |shape R k x|≤‖realTorusMode k‖ :=
  (Real.norm_eq_abs _).symm.le.trans ((realTorusMode k).norm_coe_le_norm _)
theorem shape_period (k : MeanZeroMode) (w : Net (frame hr)) (x : V) :
    shape R k ((w:V)+x)=shape R k x := by rw [shape,chart_period hr];rfl

theorem shape_sq (k l : MeanZeroMode) :
    (∫ x,shape R k x * shape R l x ∂cellVolume (frame hr)) =
      vol hr*(if k=l then 1 else 0) := by
  rw [←real_mode_integral_orthonormal]
  exact cell_haar hr (realTorusMode k * realTorusMode l)

end UV.SlabPhoton.Harmonics

end

/-! The two real Fourier slots at k and −k rotate together under physical translation. Only nonzero momenta enter. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


open private negativeMode firstActive_neg firstActive_nonzero from UV.ContinueCurvatureModes

def mate (k : MeanZeroMode) : MeanZeroMode := ⟨-k.1,neg_ne_zero.mpr k.2⟩
theorem mate_injective : Function.Injective mate :=
  fun _ _ h => Subtype.ext (neg_injective (congrArg Subtype.val h))
theorem reverse_phase (k : TorusMode) (x : V) : phaseLinear (-k) x= -phaseLinear k x := by
  simp [phaseLinear_apply,Finset.sum_neg_distrib]

theorem shape_read (R : ℝ) (k : MeanZeroMode) (x : V) :
    shape R k x = if 0<k.1 (firstActive k) then sqrt 2*cos (phaseLinear k (R⁻¹ • x))
      else -sqrt 2*sin (phaseLinear k (R⁻¹ • x)) := by
  rw [shape,chart,realTorusMode_cover_eq,modeOnCover]
  split
  · rfl
  dsimp only
  rw [reverse_phase,Real.sin_neg,smul_eq_mul,mul_neg,neg_mul]

def turn (R : ℝ) (d : V) (k : MeanZeroMode) := phaseLinear k (R⁻¹ • d)
def horizontal (R : ℝ) (d : V) (k : MeanZeroMode) := cos (turn R d k)-1
def vertical (R : ℝ) (d : V) (k : MeanZeroMode) := -sin (turn R d k)

theorem sideband (R : ℝ) (k : MeanZeroMode) (x d : V) :
    shape R k (x+d)-shape R k x =
      horizontal R d k*shape R k x + vertical R d k*shape R (mate k) x := by
  have hm : firstActive (mate k)=firstActive k := firstActive_neg k
  have hk := firstActive_nonzero k
  simp only [horizontal,vertical,turn,shape_read,hm,show (mate k).1= -k.1 from rfl,
    Pi.neg_apply,reverse_phase,Real.cos_neg,Real.sin_neg,smul_add,map_add,Real.cos_add,
    Real.sin_add]
  rcases lt_or_gt_of_ne hk with hs|hs
  · rw [if_neg hs.not_gt,if_neg hs.not_gt,if_pos (neg_pos.mpr hs)];ring
  · rw [if_pos hs,if_pos hs,if_neg (not_lt_of_ge (neg_nonpos.mpr hs.le))];ring

theorem turn_size {R : ℝ} (hr : 0<R) (d : V) (k : MeanZeroMode) :
    |turn R d k|≤latticeFrequency k*(‖d‖/R) := by
  rw [turn,←Real.norm_eq_abs]
  apply ((phaseLinear k).le_opNorm _).trans_eq
  rw [phaseLinear_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,div_eq_inv_mul]

theorem horizontal_bound {R : ℝ} (hr : 0<R) (d : V) (k : MeanZeroMode) :
    |horizontal R d k|≤latticeFrequency k*(‖d‖/R) :=
  (cos_distance _).trans (turn_size hr d k)
theorem vertical_bound {R : ℝ} (hr : 0<R) (d : V) (k : MeanZeroMode) :
    |vertical R d k|≤latticeFrequency k*(‖d‖/R) := by
  rw [vertical,abs_neg]
  exact Real.abs_sin_le_abs.trans (turn_size hr d k)

end UV.SlabPhoton.Harmonics

end

/-! Parseval for arbitrary finite sets of real vector-valued Fourier modes with respect to the actual, unnormalized volume. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


local instance : Fact (0<(2:ℝ)*π) := ⟨by positivity⟩
variable {R : ℝ} (hr : 0<R) {I : Type} [Fintype I]
    (k : I → MeanZeroMode) (Z : I → V)

def wave (R : ℝ) (k : I → MeanZeroMode) (Z : I → V) (x : V) :=
  ∑ i,shape R (k i) x • Z i
def vpower (Z : I → V) := ∑ i,‖Z i‖^2

omit [Fintype I] in
theorem shape_product (i j : I) :
    Integrable (fun x => shape R (k i) x*shape R (k j) x) (cellVolume (frame hr)) := by
  apply bounded_int _ ((shape_cont _ _).mul (shape_cont _ _)).aestronglyMeasurable
    (B:=‖realTorusMode (k i)‖*‖realTorusMode (k j)‖)
  intro x
  rw [abs_mul]
  exact mul_le_mul (shape_bound ..) (shape_bound ..) (abs_nonneg _) (norm_nonneg _)

theorem wave_expand (R : ℝ) (x : V) :
    ‖wave R k Z x‖^2 = ∑ i,∑ j,(shape R (k i) x*shape R (k j) x)*⟪Z i,Z j⟫ := by
  rw [←real_inner_self_eq_norm_sq,wave,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm]

theorem wave_integral (hk : Function.Injective k) :
    Integrable (fun x => ‖wave R k Z x‖^2) (cellVolume (frame hr)) ∧
    (∫ x,‖wave R k Z x‖^2 ∂cellVolume (frame hr)) = vol hr*vpower Z := by
  classical
  let f (i j : I) (x : V) := shape R (k i) x*shape R (k j) x*⟪Z i,Z j⟫
  have hi (i j) : Integrable (f i j) (cellVolume (frame hr)) :=
    (shape_product hr k i j).mul_const _
  have hj (i) : Integrable (fun x => ∑ j, f i j x) (cellVolume (frame hr)) :=
    integrable_finset_sum _ fun j _ => hi i j
  simp_rw [wave_expand]
  refine ⟨integrable_finset_sum _ (fun i _ => hj i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hj i),vpower,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  simp only [f,integral_mul_const,shape_sq,hk.eq_iff]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl,mul_one,real_inner_self_eq_norm_sq]
  · intro j _ h
    rw [if_neg (Ne.symm h),mul_zero,zero_mul]
  · simp

end UV.SlabPhoton.Harmonics

end

/-! An L² translation bound with a harmless absolute factor four. Both rotated real slots are included even for an asymmetric Fourier truncation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


open private frequency_ge_one from UV.HeatLinkMaxwellModes
variable {R : ℝ} (hr : 0<R) {I : Type} [Fintype I] (k : I → MeanZeroMode) (Z : I → V)
def strength (k : I → MeanZeroMode) (Z : I → V) :=
  ∑ i,(latticeFrequency (k i)*‖Z i‖)^2

theorem power_le : vpower Z≤strength k Z := by
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _)
    (frequency_ge_one (k i))) _

def planePart (k : I → MeanZeroMode) (Z : I → V) (f : MeanZeroMode → ℝ) :=
  fun i => f (k i) • Z i

theorem rotated (R : ℝ) (d x : V) :
    diff (wave R k Z) x d =
      wave R k (planePart k Z (horizontal R d)) x +
        wave R (mate ∘ k) (planePart k Z (vertical R d)) x := by
  rw [diff,wave,wave,wave,wave,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [←sub_smul,sideband,planePart,Function.comp_apply,smul_smul,add_smul]
  rw [mul_comm (horizontal ..),mul_comm (vertical ..)]

theorem rotated_power {d : V} {f : MeanZeroMode → ℝ}
    (hf : ∀ i,|f i|≤latticeFrequency i*(‖d‖/R)) :
    vpower (planePart k Z f)≤(‖d‖/R)^2*strength k Z := by
  rw [vpower,strength,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [planePart,norm_smul,Real.norm_eq_abs,← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_right (hf (k i)) (norm_nonneg _)).trans_eq (by ring)

theorem translation_price (hk : Function.Injective k) (d : V) :
    (∫ x,‖diff (wave R k Z) x d‖^2 ∂cellVolume (frame hr)) ≤
      4*vol hr*(‖d‖/R)^2*strength k Z := by
  let A := planePart k Z (horizontal R d)
  let B := planePart k Z (vertical R d)
  obtain ⟨ha,he⟩ := wave_integral hr k A hk
  obtain ⟨hb,hf⟩ := wave_integral hr (mate ∘ k) B (mate_injective.comp hk)
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
    ((ha.add hb).const_mul 2) ?_)
  · simp only [Pi.add_def,integral_const_mul,integral_add ha hb,he,hf]
    have h₁ : vpower A≤_ := rotated_power k Z (horizontal_bound hr d)
    have h₂ : vpower B≤_ := rotated_power k Z (vertical_bound hr d)
    have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (vol_pos hr).le
    linarith
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [rotated]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
  change (‖wave R k A x‖+‖wave R (mate ∘ k) B x‖)^2≤
    2*(‖wave R k A x‖^2+‖wave R (mate ∘ k) B x‖^2)
  nlinarith [sq_nonneg (‖wave R k A x‖-‖wave R (mate ∘ k) B x‖)]

end UV.SlabPhoton.Harmonics

end

/-! The finite harmonic readout is a smooth periodic connection on the original sector plane. The preparation uses the transverse orthogonal projection and the fixed positive readout depth. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


local instance : Fact (0<(2:ℝ)*π) := ⟨by positivity⟩
variable {R : ℝ} (hr : 0<R) {I : Type} [Fintype I]
    (k : I → MeanZeroMode) (Z : I → V)
theorem wave_smooth (R : ℝ) : ContDiff ℝ ∞ (wave R k Z) := by
  apply ContDiff.sum
  intro i _
  have hs : ContDiff ℝ ∞ (shape R (k i)) := by
    unfold shape chart
    simp only [realTorusMode_cover_eq]
    exact (modeOnCover_contDiff (k i) ∞).comp (contDiff_const.smul contDiff_id)
  exact hs.smul contDiff_const

def waves : Connection (frame hr) where
  A := wave R k Z
  ha := (wave_smooth k Z R).continuous
  M := ∑ i, ‖realTorusMode (k i)‖*‖Z i‖
  hm := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  hb x := by
    apply (norm_sum_le ..).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (shape_bound ..) (norm_nonneg _)
  smooth := wave_smooth k Z R
  periodic w x := by simp only [wave,shape_period hr]

def normalize (hr : 0<R) := R / √(vol hr)
theorem normalizing : vol hr*normalize hr^2=R^2 := by
  rw [normalize,div_pow,Real.sq_sqrt (vol_pos hr).le]
  have hv := vol_pos hr
  field_simp

abbrev Slots (I : Type) := I × Fin 2 × Fin 4
def input (X : Slots I → ℝ) (i : I) : V :=
  WithLp.toLp 2 (fun j => X (i,0,j))
def transverse (k : MeanZeroMode) := (ℝ ∙ phaseVector k)ᗮ.starProjection
def screen (a R : ℝ) (k : MeanZeroMode) := exp (-(a/R)*latticeFrequency k)
def loadMode (hr : 0<R) (a : ℝ) (k : MeanZeroMode) (x : V) :=
  (normalize hr * screen a R k / latticeFrequency k) • transverse k x
def feeds (hr : 0<R) (a : ℝ) (k : I → MeanZeroMode) (X : Slots I → ℝ) :=
  fun i => loadMode hr a (k i) (input X i)
def finiteField (hr : 0<R) (a : ℝ) (k : I → MeanZeroMode) (X : Slots I → ℝ) :=
  waves hr k (feeds hr a k X)

end UV.SlabPhoton.Harmonics

end

/-! The four unit axes give the physical Maxwell norm. The unused slots do not contribute to the connection. No scale grows with the number of modes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


open private frequency_ge_one from UV.HeatLinkMaxwellModes
variable {R a : ℝ} (hr : 0<R) (ha : 0<a) {I : Type} [Fintype I]
    (k : I → MeanZeroMode) (X : Slots I → ℝ)

theorem input_price : vpower (input X)≤power X := by
  rw [vpower,power,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type]
  apply le_trans _ (Finset.single_le_sum (f:=fun j : Fin 2 => ∑ l,X (i,j,l)^2)
    (fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ 0))
  simp only [input,EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,le_refl]

theorem norm_transverse (p : MeanZeroMode) (x : V) : ‖transverse p x‖≤‖x‖ :=
  ((transverse p).le_opNorm x).trans ((mul_le_mul_of_nonneg_right
    (ℝ ∙ phaseVector p)ᗮ.starProjection_norm_le (norm_nonneg x)).trans_eq (one_mul _))

include ha
theorem feed_bound (p : MeanZeroMode) (x : V) :
    latticeFrequency p*‖loadMode hr a p x‖ ≤ normalize hr*‖x‖ := by
  have hp := zero_lt_one.trans_le (frequency_ge_one p)
  have hv := vol_pos hr
  have hn : 0<normalize hr := by unfold normalize;positivity
  have hs : 0≤screen a R p := (exp_pos _).le
  have hu : screen a R p≤1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hp.le)
  rw [loadMode,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    0≤normalize hr*screen a R p/latticeFrequency p),←mul_assoc,
    mul_div_cancel₀ _ hp.ne']
  exact mul_le_mul (mul_le_of_le_one_right hn.le hu) (norm_transverse p x)
    (norm_nonneg _) hn.le

theorem strength_bound : vol hr * strength k (feeds hr a k X) ≤ R^2*power X := by
  have h : strength k (feeds hr a k X) ≤ normalize hr^2*vpower (input X) := by
    rw [strength,vpower,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    have ht := zero_lt_one.trans_le (frequency_ge_one (k i))
    exact pow_le_pow_left₀ (mul_nonneg ht.le (norm_nonneg _)) (feed_bound hr ha _ _) _
  apply (mul_le_mul_of_nonneg_left h (vol_pos hr).le).trans
  rw [←mul_assoc,normalizing]
  exact mul_le_mul_of_nonneg_left (input_price X) (sq_nonneg _)

theorem controlled (hk : Function.Injective k) :
    Controlled (finiteField hr a k X) (4*power X) := by
  let Z := feeds hr a k X
  have h := strength_bound hr ha k X
  have hX : 0≤power X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by positivity,?_,?_⟩
  · change (∫ x,‖wave R k Z x‖^2 ∂cellVolume (frame hr)) ≤ _
    rw [(wave_integral hr k Z hk).2]
    apply (mul_le_mul_of_nonneg_left (power_le k Z) (vol_pos hr).le).trans
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  intro d
  apply (translation_price hr k Z hk d).trans
  apply le_trans _ ((mul_le_mul_of_nonneg_left h
    (show 0≤4*(‖d‖/R)^2 by positivity)).trans_eq ?_)
  · unfold Z;exact le_of_eq (by ring)
  field_simp

end UV.SlabPhoton.Harmonics

end

/-! Uniform control of the background implies convergence of the same Fredholm weight. This step is at fixed volume and does not truncate the winding series. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.BoundedHop UV.RelativeSoft.Chord UV.CellSpectrum Cells UV.WilsonCharge
variable {b : Frame} {a c : ℝ} {F G : Connection b}
   (h : ∀ x,‖F.A x-G.A x‖ ≤ c)
include h

theorem phase_gap (e : ℝ) (x z : V) :
    ‖chordPhase e F.A x z-chordPhase e G.A x z‖ ≤ |e| * (c*‖z‖) := by
  let B := fun x => F.A x-G.A x
  have he : line F.A x z-line G.A x z = line B x z := by
    simp only [line,B,inner_sub_right]
    exact (intervalIntegral.integral_sub (line_int F x z) (line_int G x z)).symm
  let t := e*line B x z
  have hh : chordPhase e F.A x z-chordPhase e G.A x z =
      (unit t-1)*unit (e*line G.A x z) := by
    rw [sub_mul,one_mul,←unit_add,show t+e*line G.A x z=e*line F.A x z by
      unfold t; rw [←he];ring]
    rfl
  rw [hh,norm_mul,unit_size,mul_one]
  apply (unit_lip t).trans
  unfold t
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (line_size (A:=B) h x z) (abs_nonneg _)

theorem kernel_gap (hb : Spaced b) (ha : 0<a) (e : ℝ) (p q : SpinPoint) :
    ‖(UV.BoundedHop.kernel b ha F.toField 0 e).val p q -
      (UV.BoundedHop.kernel b ha G.toField 0 e).val p q‖ ≤
      |e| * c * expense a 1 := by
  have hc : 0≤c := (norm_nonneg _).trans (h 0)
  obtain ⟨hs,ht⟩ := folded_moment hb ha p.1 q.1 1
  let v := path (b:=b) p.1 q.1
  let f (A : V → V) (w : Net b) := liftedEntry a e A p.1 (v w) p.2 q.2
  have he (w) : ‖f F.A w-f G.A w‖ ≤ |e| * c * (‖v w‖^1*liftSize a (v w)) := by
    simp only [f,liftedEntry,← sub_mul,norm_mul,pow_one]
    have hk : ‖spinKernel a (v w) p.2 q.2‖ ≤ liftSize a (v w) := by
      rw [←spinHS_norm ha]
      exact PiLp.norm_apply_le (spinHS a (v w)) (p.2,q.2)
    exact (mul_le_mul (phase_gap h e p.1 (v w)) hk (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hh := (endpoint_entry_limit b ha e F.A p.1 q.1 p.2 q.2).sub
    (endpoint_entry_limit b ha e G.A p.1 q.1 p.2 q.2)
  simp only [UV.BoundedHop.kernel,entry_zero b ha]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (show 0≤|e| *c by positivity))
  rw [←tsum_mul_left,←hh.tsum_eq]
  have hz := (hs.mul_left (|e| *c)).of_nonneg_of_le
    (fun w => norm_nonneg (f F.A w-f G.A w)) he
  exact (norm_tsum_le_tsum_norm hz).trans (hz.tsum_le_tsum he (hs.mul_left _))

end UV.SlabPhoton.Periodic

end

/-! Strong convergence of real harmonic samples on a fixed torus suffices for the unexpanded weight and its ordinary logarithm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.BoundedHop UV.CellSpectrum Cells
variable {b : Frame} {a : ℝ} (hb : Spaced b) (ha : 0<a) (e m : ℝ)
    {α : Type} {l : Filter α} {F : α → Connection b} {G : Connection b}
def UniformField (F : α → Connection b) (l : Filter α) (G : Connection b) :=
  ∀ c : ℝ,0<c → ∀ᶠ t in l,∀ x,‖(F t).A x-G.A x‖≤c

include hb
theorem weight_limit (h : UniformField F l G) :
    Tendsto (fun t => weightAt ha e m (F t)) l (𝓝 (weightAt ha e m G)) := by
  let K (U : Connection b) := UV.BoundedHop.kernel b ha U.toField 0 e
  have hh : ∀ c : ℝ,0<c → ∀ᶠ t in l,∀ x y,‖(K (F t)).val x y-(K G).val x y‖≤c := by
    intro c hc
    have hg := expense_nn a 1
    let u := c/(1+|e| *expense a 1)
    have hu : 0<u := by unfold u;positivity
    filter_upwards [h u hu] with t ht
    intro x y
    apply (kernel_gap ht hb ha e x y).trans
    have he : u*(1+|e| *expense a 1)=c := div_mul_cancel₀ _ (by positivity)
    linarith
  have h' : Tendsto (fun t => (weightAt ha e m (F t):ℂ)) l (𝓝 (weightAt ha e m G:ℂ)) := by
    simp_rw [exact_weight]
    exact restored_limit (spinVolume b) m (blockBasis (position b)) _ _ hh
  exact (Complex.continuous_re.tendsto _).comp h'

theorem log_limit (h : UniformField F l G) :
    Tendsto (fun t => logAt ha e m (F t)) l (𝓝 (logAt ha e m G)) :=
  (weight_limit hb ha e m h).log (weight_pos ha e m G).ne'

end UV.SlabPhoton.Periodic

end

/-! The finite readout is real-linear in the original Gaussian coordinates and continuous in the uniform spatial norm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R : ℝ} (hr : 0<R) (a : ℝ) {I : Type} [Fintype I]
    (k : I → MeanZeroMode) (X Y : Slots I → ℝ)

omit [Fintype I] in
theorem input_add (i : I) : input (X+Y) i=input X i+input Y i := by ext;rfl
omit [Fintype I] in
theorem input_sub (i : I) : input (X-Y) i=input X i-input Y i := by ext;rfl

theorem finite_add (p : V) :
    (finiteField hr a k (X+Y)).A p = (finiteField hr a k X).A p + (finiteField hr a k Y).A p := by
  simp only [finiteField,waves,wave,feeds,input_add,loadMode,map_add,smul_add,Finset.sum_add_distrib]

theorem finite_sub (p : V) :
    (finiteField hr a k (X-Y)).A p = (finiteField hr a k X).A p - (finiteField hr a k Y).A p := by
  simp only [finiteField,waves,wave,feeds,input_sub,loadMode,map_sub,smul_sub,Finset.sum_sub_distrib]

omit [Fintype I] in
theorem feed_cont (i : I) : Continuous (fun Z => feeds hr a k Z i) := by
  have h : Continuous (fun Z => input Z i) := by
    unfold input
    fun_prop
  unfold feeds loadMode
  exact continuous_const.smul ((transverse (k i)).continuous.comp h)

theorem finite_uniform :
    UniformField (finiteField hr a k) (𝓝 X) (finiteField hr a k X) := by
  let Z := feeds hr a k
  let g (Y : Slots I → ℝ) := ∑ i, ‖realTorusMode (k i)‖*‖Z Y i-Z X i‖
  have hg : Continuous g :=
    continuous_finset_sum _ fun i _ =>
      continuous_const.mul (((feed_cont hr a k i).sub continuous_const).norm)
  have hx : g X=0 := by simp [g]
  intro c hc
  filter_upwards [(hg.tendsto X).eventually (gt_mem_nhds (hx.trans_lt hc))] with Y hY
  intro x
  apply le_trans _ hY.le
  change ‖wave R k (Z Y) x - wave R k (Z X) x‖≤_
  rw [wave,wave,←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [←smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (shape_bound ..) (norm_nonneg _)

end UV.SlabPhoton.Harmonics

end

/-! The source preparation has variance 1/2 in each coordinate. The √2 rescaling restores the ordinary Maxwell normalization exactly on the same infinite product. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


open ProbabilityTheory UV.FurtherCurvatureLine UV.ContinueCurvatureGaussian
open scoped NNReal

def standardized (X : Sample) (i : ModeSlot 4) := sqrt 2 * X i

theorem source_scale :
    sourceGaussianBase.map (fun x : ℝ => sqrt 2*x) = gaussianReal 0 1 := by
  rw [sourceGaussianBase_eq_gaussianReal,gaussianReal_map_const_mul,mul_zero]
  congr 1
  ext
  norm_num

theorem normalized_law :
    MeasurePreserving standardized (commonGaussian 4) (white (ModeSlot 4)) := by
  refine ⟨measurable_pi_lambda _ (fun i => measurable_const.mul (measurable_pi_apply i)),?_⟩
  haveI : IsProbabilityMeasure sourceGaussianBase := by
    rw [sourceGaussianBase_eq_gaussianReal]
    infer_instance
  apply Eq.trans (Measure.infinitePi_map_pi
    (μ:=fun _ : ModeSlot 4 => sourceGaussianBase)
    (f:=fun _ x => sqrt 2*x) (fun _ => by fun_prop))
  unfold white
  congr 1
  exact funext (fun _ => source_scale)

def embed (s : Finset MeanZeroMode) (i : Slots s) : ModeSlot 4 := (i.1.1,i.2)
theorem embed_inj (s : Finset MeanZeroMode) : Function.Injective (embed s) := by
  intro i j h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : ModeSlot 4 => z.2) h)

def cut (s : Finset MeanZeroMode) (X : Sample) := fun i => standardized X (embed s i)
theorem cut_law (s : Finset MeanZeroMode) :
    MeasurePreserving (cut s) (commonGaussian 4) (iid (Slots s)) :=
  (coordinates (embed s) (embed_inj s)).comp normalized_law

end UV.SlabPhoton.Harmonics

end

/-! The uncut connection is the smooth harmonic lift from the common Maxwell sample, pulled back to the physical chart at the original positive depth. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


local instance : Fact (0<(2:ℝ)*π) := ⟨by positivity⟩
variable {R a : ℝ} (hr : 0<R) (ha : 0<a) (X : Sample)
def actual (hr : 0<R) (a : ℝ) (X : Sample) :=
  fun x : V => field (normalize hr) (a/R) X (R⁻¹ • x)
def seriesComponent (a R : ℝ) (X : Sample) (i : Fin 4) :=
  UV.HeatLinkMaxwell.component (a/R) (osAxis i) X

theorem actual_read (a : ℝ) (x : V) (i : Fin 4) :
    actual hr a X x i = normalize hr * seriesComponent a R X i (chart R x) := rfl

include ha in
theorem actual_smooth : ContDiff ℝ ∞ (actual hr a X) :=
  (field_smooth _ (div_pos ha hr) X).comp (contDiff_const.smul contDiff_id)

def realField (hr : 0<R) (ha : 0<a) (X : Sample) : Connection (frame hr) where
  A := actual hr a X
  ha := (actual_smooth hr ha X).continuous
  M := ∑ i, |normalize hr| * ‖seriesComponent a R X i‖
  hm := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  hb x := by
    apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
    rw [EuclideanSpace.norm_sq_eq]
    apply le_trans _ (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ =>
      mul_nonneg (abs_nonneg _) (norm_nonneg _)))
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [actual_read,norm_mul,Real.norm_eq_abs (normalize hr)]
    exact mul_le_mul_of_nonneg_left ((seriesComponent a R X i).norm_coe_le_norm _) (abs_nonneg _)
  smooth := actual_smooth hr ha X
  periodic w x := by ext i;rw [actual_read,actual_read,chart_period hr]

theorem actual_zero (a : ℝ) (ha : 0<a) (i : Fin 4) :
    (∫ x,actual hr a X x i ∂cellVolume (frame hr))=0 := by
  simp_rw [actual_read]
  rw [integral_const_mul,cell_haar hr (seriesComponent a R X i),
    seriesComponent,component_mean_zero (div_pos ha hr),mul_zero,mul_zero]

end UV.SlabPhoton.Harmonics

end

/-! These finite fields are exactly the signed real Fourier finiteReadout sums of the uncut connection. The same samples, axes and scale occur on the two sides. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


local instance : Fact (0<(2:ℝ)*π) := ⟨by positivity⟩
variable {R : ℝ} (hr : 0<R) (a : ℝ) (X : Sample) (s : Finset MeanZeroMode)

def truncated (hr : 0<R) (a : ℝ) (s : Finset MeanZeroMode) (X : Sample) :=
  finiteField hr a (fun k : s => k.val) (cut s X)

theorem axis_read (i : Fin 4) (x : V) : ⟪(osAxis i).val,x⟫=x i := by
  simp [osAxis,PiLp.inner_apply,RCLike.inner_apply,EuclideanSpace.single_apply,mul_ite]

theorem input_scaled (k : s) :
    input (cut s X) k =
      sqrt 2 • (WithLp.toLp 2 (fun j => X (slot k j)) : V) := by
  ext j
  rfl

theorem load_scaled (k : s) :
    loadMode hr a k (input (cut s X) k) =
    (normalize hr * screen a R k) • boundaryVector k X := by
  rw [input_scaled,loadMode,map_smul,smul_smul,boundaryVector,frequency_norm,smul_smul]
  congr 1
  ring

theorem read_scaled (hX : X∈regularSet) (k : s) (i : Fin 4) :
    loadMode hr a k (input (cut s X) k) i =
    normalize hr * readCoefficient (a/R) k (osAxis i) X := by
  rw [load_scaled,PiLp.smul_apply,smul_eq_mul,readCoefficient,
    polarization_mode,axis_read,screen]
  simp only [UV.HeatLinkMaxwell.sample,if_pos hX,mul_assoc]

def finiteReadout (a R : ℝ) (X : Sample) (i : Fin 4) (s : Finset MeanZeroMode) :=
  ∑ k∈s,term (a/R) (osAxis i) X k

theorem finite_read (hX : X∈regularSet) (x : V) (i : Fin 4) :
    (truncated hr a s X).A x i = normalize hr * finiteReadout a R X i s (chart R x) := by
  change EuclideanSpace.proj (𝕜:=ℝ) i
    (∑ k : s,shape R k x • loadMode hr a k (input (cut s X) k)) = _
  rw [map_sum,finiteReadout]
  conv_rhs => rw [← Finset.sum_attach]
  simp only [Finset.attach_eq_univ,ContinuousMap.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (shape R k.1 x • loadMode hr a k.1 (input (cut s X) k)) i = _
  rw [PiLp.smul_apply,smul_eq_mul,read_scaled hr a X s hX]
  simp only [term,ContinuousMap.smul_apply,smul_eq_mul,shape]
  ring

end UV.SlabPhoton.Harmonics

end

/-! Uniform convergence of the actual filtered fields almost surely. Taking the determinant uses all spatial modes and the entire smooth charge dependence. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


local instance : Fact (0<(2:ℝ)*π) := ⟨by positivity⟩
variable {R a : ℝ} (hr : 0<R) (ha : 0<a) (X : Sample)

include hr ha in
theorem partial_limit (i : Fin 4) :
    Tendsto (finiteReadout a R X i) atTop (𝓝 (seriesComponent a R X i)) :=
  (term_summable (div_pos ha hr) (osAxis i) X).of_norm.hasSum

theorem physical_limit (hX : X∈regularSet) :
    UniformField (fun s => truncated hr a s X) atTop (realField hr ha X) := by
  let f (s : Finset MeanZeroMode) (i : Fin 4) :=
    |normalize hr| * ‖finiteReadout a R X i s-seriesComponent a R X i‖
  have h (i : Fin 4) : Tendsto (fun s => f s i) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      ((partial_limit hr ha X i).sub (tendsto_const_nhds (x:=seriesComponent a R X i))).norm.const_mul
        |normalize hr|
  have hs : Tendsto (fun s => ∑ i,f s i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => h i)
  intro c hc
  filter_upwards [hs.eventually (gt_mem_nhds hc)] with s hs'
  intro x
  apply le_trans _ hs'.le
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
  rw [EuclideanSpace.norm_sq_eq]
  apply le_trans _ (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ =>
    mul_nonneg (abs_nonneg _) (norm_nonneg _)))
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [PiLp.sub_apply,finite_read hr a X s hX]
  change ‖_ - actual hr a X x i‖≤_
  rw [actual_read,←mul_sub,norm_mul,Real.norm_eq_abs (normalize hr)]
  exact mul_le_mul_of_nonneg_left
    ((finiteReadout a R X i s-seriesComponent a R X i).norm_coe_le_norm _) (abs_nonneg _)

def exactWeight (hr : 0<R) (ha : 0<a) (e m : ℝ) (X : Sample) :=
  weightAt ha e m (realField hr ha X)
def projectedWeight (hr : 0<R) (ha : 0<a) (e m : ℝ) (s : Finset MeanZeroMode) (X : Sample) :=
  weightAt ha e m (truncated hr a s X)

theorem projected_limit (hR : 1≤R) (e m : ℝ) :
    ∀ᵐ X ∂commonGaussian 4,
      Tendsto (fun s => projectedWeight hr ha e m s X) atTop (𝓝 (exactWeight hr ha e m X)) :=
  regular_ae.mono fun X hX =>
    Periodic.weight_limit (period_gap hr hR) ha e m (physical_limit hr ha X hX)

end UV.SlabPhoton.Harmonics

end

/-! Unexpanded finite-mode comparison for the determinant itself. The curvature coefficient works simultaneously for every torus, every finite projection and every real background. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R a m : ℝ} (hr : 0<R) (hR : 1≤R) (ha : 0<a) (hm : 0<m)
  (e : ℝ) {I : Type} [Fintype I] (k : I → MeanZeroMode)

def coefficient (a : ℝ) (hm : 0<m) := 1+4*fullConstant a hm
theorem coeff_pos : 0<coefficient a hm :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num) (full_nn a hm))
def logProjected (hr : 0<R) (ha : 0<a) (e m : ℝ) (k : I → MeanZeroMode) (X : Slots I → ℝ) :=
  logAt ha e m (finiteField hr a k X)

include hR
theorem projected_cont (m : ℝ) : Continuous (logProjected hr ha e m k) :=
  continuous_iff_continuousAt.mpr fun X =>
    log_limit (period_gap hr hR) ha e m (finite_uniform hr a k X)

theorem projected_second (hk : Function.Injective k) (X Y : Slots I → ℝ) :
    |logProjected hr ha e m k (X+Y)+logProjected hr ha e m k (X-Y)-
      2*logProjected hr ha e m k X|≤coefficient a hm*e^2*power Y := by
  have h := exact_second_difference hR ha hm (finite_add hr a k X Y) (finite_sub hr a k X Y)
    (controlled hr ha k Y hk) e
  apply h.trans
  unfold coefficient
  have hp : 0≤power Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_nonneg (sq_nonneg e) hp]

theorem cutoff_susceptibility (s : Finset MeanZeroMode) (u : Slots s → ℝ) :
    Between (coefficient a hm*e^2) (power u)
      (variance (commonGaussian 4) (projectedWeight hr ha e m s)
        (fun X => pairing u (cut s X))) := by
  let j := fun i : s => i.val
  have h : ∃ C : ℝ,∀ x,logProjected hr ha e m j x≤C :=
    ⟨Real.log (maxWeight ha m (frame hr)),fun x =>
      Real.log_le_log (weight_pos ha e m _) (weight_interval ha e m (finiteField hr a j x)).2⟩
  have ht := finite_comparison (cut_law s) (projected_cont hr hR ha e j m) h
    (mul_nonneg (coeff_pos hm (a:=a)).le (sq_nonneg e))
    (projected_second hr hR ha hm e j Subtype.val_injective) u
  simpa only [logProjected,logAt,Real.exp_log (weight_pos ..),projectedWeight,truncated,j]
    using ht

end UV.SlabPhoton.Harmonics

end

/-! At fixed R the full weight is measurable, positive and uniformly dominated. The denominator of the exact variance is at least one. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R a : ℝ} (hr : 0<R) (hR : 1≤R) (ha : 0<a) (e m : ℝ)

theorem projected_dom (s : Finset MeanZeroMode) :
    ∀ᵐ X ∂commonGaussian 4,‖projectedWeight hr ha e m s X‖ ≤ maxWeight ha m (frame hr) :=
  ae_of_all _ (fun X => (Real.norm_of_nonneg
    (weight_pos ha e m (truncated hr a s X)).le).le.trans
      (weight_interval ha e m (truncated hr a s X)).2)

theorem exact_dom : ∀ᵐ X ∂commonGaussian 4, ‖exactWeight hr ha e m X‖≤maxWeight ha m (frame hr) :=
  ae_of_all _ (fun X => (Real.norm_of_nonneg
    (weight_pos ha e m (realField hr ha X)).le).le.trans
      (weight_interval ha e m (realField hr ha X)).2)

include hR
theorem projected_meas (s : Finset MeanZeroMode) :
    AEStronglyMeasurable (projectedWeight hr ha e m s) (commonGaussian 4) := by
  have he : projectedWeight hr ha e m s =
      fun X => Real.exp (logProjected hr ha e m (fun k : s => k.val) (cut s X)) := by
    funext X
    simp only [logProjected,logAt,Real.exp_log (weight_pos ..),projectedWeight,truncated]
  rw [he]
  exact ((projected_cont hr hR ha e (fun k : s => k.val) m).rexp.measurable.comp
    (cut_law s).measurable).aestronglyMeasurable

theorem actual_meas : AEStronglyMeasurable (exactWeight hr ha e m) (commonGaussian 4) :=
  aestronglyMeasurable_of_tendsto_ae atTop (projected_meas hr hR ha e m)
    (projected_limit hr ha hR e m)

theorem normalization :
    1≤∫ X,exactWeight hr ha e m X ∂commonGaussian 4 := by
  have hi : Integrable (exactWeight hr ha e m) (commonGaussian 4) :=
    (integrable_const _).mono' (actual_meas hr hR ha e m) (exact_dom hr ha e m)
  have h := integral_mono (integrable_const (1:ℝ)) hi
    (fun X => (weight_interval ha e m (realField hr ha X)).1)
  simpa using h

end UV.SlabPhoton.Harmonics

end

/-! A fixed cylinder may use any individual signed mode and unit axis. It is unchanged in every sufficiently large finite projection, also for a non-initial finite set. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


open scoped Classical
variable {s : Finset MeanZeroMode} {t : Finset (ModeSlot 4)}
  (h : t.image Prod.fst ⊆ s) (u : Sample)

def restrictedTest (s : Finset MeanZeroMode) (t : Finset (ModeSlot 4)) (u : Sample) :=
  fun i => if embed s i ∈ t then u (embed s i) else 0

include h
theorem through_slots (v : Sample) :
    (∑ i : Slots s, if embed s i∈t then v (embed s i) else 0) = ∑ i∈t,v i := by
  let M := Finset.univ.image (embed s)
  have ht : t ⊆ M := by
    intro i hi
    have he : i.1 ∈ s := h (Finset.mem_image_of_mem Prod.fst hi)
    exact Finset.mem_image.mpr ⟨(⟨i.1,he⟩,i.2),Finset.mem_univ _,rfl⟩
  let f := fun i => if i∈t then v i else 0
  have hu : (∑ i∈M,f i)=∑ i∈t,f i :=
    (Finset.sum_subset ht (fun i _ hi => if_neg hi)).symm
  rw [show M=Finset.univ.image (embed s) from rfl,Finset.sum_image (embed_inj s).injOn] at hu
  exact hu.trans (Finset.sum_congr rfl fun i hi => if_pos hi)

theorem restrict_power : power (restrictedTest s t u)=cost t u := by
  simpa only [power,restrictedTest,ite_pow,zero_pow (show 2≠0 by decide),cost]
    using through_slots h (fun i => u i^2)

theorem restrict_pairing (X : Sample) :
    pairing (restrictedTest s t u) (cut s X)=cylinder t u (standardized X) := by
  simpa only [pairing,restrictedTest,ite_mul,zero_mul,cut,cylinder]
    using through_slots h (fun i => u i*standardized X i)

end UV.SlabPhoton.Harmonics

end

/-! The centered susceptibility for every square summable probe is sandwiched by its free value. The lower side has no weak-charge restriction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R a m : ℝ} (hr : 0<R) (hR : 1≤R) (ha : 0<a) (hm : 0<m) (e : ℝ)

def observed (hr : 0<R) (ha : 0<a) (m e : ℝ) (u : Sample) :=
  variance (commonGaussian 4) (exactWeight hr ha e m) (isonormal normalized_law u)

include hR
theorem cylinder_inequality (u : Sample) (t : Finset (ModeSlot 4)) :
    Between (coefficient a hm*e^2) (cost t u)
      (variance (commonGaussian 4) (exactWeight hr ha e m)
        (fun X => cylinder t u (standardized X))) := by
  apply cut_test normalized_law (projected_meas hr hR ha e m) (projected_dom hr ha e m)
    (zero_lt_one.trans_le (normalization hr hR ha e m)).ne' (projected_limit hr ha hR e m) t u
  filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs
  have h := cutoff_susceptibility hr hR ha hm e s (restrictedTest s t u)
  simp_rw [restrict_power hs u,restrict_pairing hs u] at h
  exact h

theorem comparison (u : Sample) (hu : Summable (fun i => u i^2)) :
    Between (coefficient a hm*e^2) (∑' i,u i^2) (observed hr ha m e u) :=
  comparison_closure normalized_law (actual_meas hr hR ha e m) (exact_dom hr ha e m) hu
    (cylinder_inequality hr hR ha hm e u)

end UV.SlabPhoton.Harmonics

end

/-! Physical momentum, zero mean and unnormalized torus L² metric. Each scalar mode has norm one. The readout is exactly exp(−a|p|) times the same unsampled transverse boundary coefficient. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


local instance : Fact (0<(2:ℝ)*π) := ⟨by positivity⟩
open private frequency_ge_one from UV.HeatLinkMaxwellModes
variable {R a : ℝ} (hr : 0<R) (ha : 0<a) (k : MeanZeroMode)
def momentum (R : ℝ) (k : MeanZeroMode) := R⁻¹ • phaseVector k
def mode (hr : 0<R) (k : MeanZeroMode) (x : V) := (√(vol hr))⁻¹*shape R k x
def boundary (R : ℝ) (k : MeanZeroMode) (X : Sample) := R • boundaryVector k X

include hr in
theorem momentum_norm : ‖momentum R k‖=latticeFrequency k/R := by
  rw [momentum,norm_smul,Real.norm_eq_abs,frequency_norm,abs_inv,abs_of_pos hr,div_eq_inv_mul]
include hr in
theorem momentum_gap : 1/R ≤ ‖momentum R k‖ := by
  rw [momentum_norm hr]
  exact div_le_div_of_nonneg_right (frequency_ge_one k) hr.le

theorem boundary_transverse (R : ℝ) (X : Sample) :
    ⟪momentum R k,boundary R k X⟫=0 := by
  rw [momentum,boundary,real_inner_smul_left,real_inner_smul_right,transverse_mode,mul_zero,mul_zero]

theorem mode_normalized (l : MeanZeroMode) :
    (∫ x,mode hr k x*mode hr l x ∂cellVolume (frame hr)) = if k=l then 1 else 0 := by
  have h (x) : mode hr k x*mode hr l x=(vol hr)⁻¹*(shape R k x*shape R l x) := by
    rw [mode,mode,mul_mul_mul_comm,←sq,inv_pow,Real.sq_sqrt (vol_pos hr).le]
  simp_rw [h]
  rw [integral_const_mul,shape_sq,inv_mul_cancel_left₀ (vol_pos hr).ne']

theorem sampled_mode (X : Sample) (hX : X∈regularSet) (i : Fin 4) :
    (∫ x,(realField hr ha X).A x i*mode hr k x ∂cellVolume (frame hr)) =
      exp (-a*‖momentum R k‖) * boundary R k X i := by
  let g : ContinuousField := seriesComponent a R X i * realTorusMode k
  have hg : (∫ Y,g Y ∂normalizedTorusVolume) =
      screen a R k * boundaryVector k X i := by
    change fourierHaarReadout k (UV.HeatLinkMaxwell.component (a/R) (osAxis i) X) = _
    rw [component_mode (div_pos ha hr),readCoefficient,polarization_mode,axis_read]
    simp only [UV.HeatLinkMaxwell.sample,if_pos hX,screen]
  have hh (x) : (realField hr ha X).A x i*mode hr k x =
      (normalize hr*(√(vol hr))⁻¹) * g (chart R x) := by
    change actual hr a X x i * mode hr k x=_
    rw [mode,actual_read,shape,mul_mul_mul_comm]
    rfl
  have hv := vol_pos hr
  have hq : (normalize hr*(√(vol hr))⁻¹)*vol hr=R := by
    rw [normalize,div_eq_mul_inv,mul_assoc R,←sq,inv_pow,Real.sq_sqrt hv.le]
    field_simp
  simp_rw [hh]
  rw [integral_const_mul,cell_haar hr g,hg,← mul_assoc,hq,boundary,PiLp.smul_apply,
    smul_eq_mul,momentum_norm hr,screen,show -(a/R)*latticeFrequency k =
      -a*(latticeFrequency k/R) by ring]
  ring

end UV.SlabPhoton.Harmonics

end

/-! The boundary observable, including its transverse projection, and the inverse Maxwell quadratic form have the same isonormal coefficients. There is no readout factor on the measured photon. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


open private frequency_ge_one from UV.HeatLinkMaxwellModes
abbrev Probe := MeanZeroMode → V
def Transverse (f : Probe) := ∀ k : MeanZeroMode, ⟪phaseVector k,f k⟫=0
def normPrice (R : ℝ) (f : Probe) (k : MeanZeroMode) := ‖f k‖^2/‖momentum R k‖^2
def inverseMaxwell (R : ℝ) (f : Probe) := ∑' k,normPrice R f k
def probeSlots (R : ℝ) (f : Probe) (i : ModeSlot 4) :=
  if i.2.1=0 then (R/latticeFrequency i.1)*(f i.1) i.2.2 else 0
def smeared (R : ℝ) (f : Probe) := isonormal normalized_law (probeSlots R f)

variable {R : ℝ} (hr : 0<R) {f : Probe}
include hr
theorem price_norm (k : MeanZeroMode) :
    normPrice R f k = (R/latticeFrequency k)^2*‖f k‖^2 := by
  rw [normPrice,momentum_norm hr,div_eq_inv_mul,←inv_pow,inv_div]

theorem price_le (k : MeanZeroMode) : normPrice R f k≤R^2*‖f k‖^2 := by
  rw [price_norm hr]
  have h := frequency_ge_one k
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg hr.le (zero_le_one.trans h)) (div_le_self hr.le h) _)
    (sq_nonneg _)

theorem finite_free (hf : Summable (fun k => ‖f k‖^2)) :
    Summable (normPrice R f) :=
  (hf.mul_left (R^2)).of_nonneg_of_le (fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
    (price_le hr)

theorem slot_sum (k : MeanZeroMode) :
    (∑ j : Fin 2 × Fin 4, probeSlots R f (k,j)^2)=normPrice R f k := by
  rw [price_norm hr,Fintype.sum_prod_type,Finset.sum_eq_single (0:Fin 2)]
  · simp only [probeSlots,if_true,mul_pow,←Finset.mul_sum,EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs,sq_abs]
  · intro j _ hj
    simp [probeSlots,hj]
  · simp

theorem gaussian_price (hf : Summable (normPrice R f)) :
    Summable (fun i => probeSlots R f i^2) ∧
      (∑' i,probeSlots R f i^2)=inverseMaxwell R f := by
  have h (k : MeanZeroMode) :
      (∑' j : Fin 2 × Fin 4,probeSlots R f (k,j)^2)=normPrice R f k := by
    rw [tsum_fintype,slot_sum hr]
  have ht : Summable (fun i => probeSlots R f i^2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun _ => summable_of_finite_support (Set.toFinite _),by simpa only [h] using hf⟩
  exact ⟨ht,ht.tsum_prod.trans (tsum_congr h)⟩

theorem exact_free_norm (hf : Summable (normPrice R f)) :
    ‖smeared R f‖^2=inverseMaxwell R f :=
  (isonormal_sq normalized_law _ (gaussian_price hr hf).1).trans (gaussian_price hr hf).2

omit hr in
theorem projected_read (ht : Transverse f) (R : ℝ) (k : MeanZeroMode) (X : Sample) :
    ⟪f k,boundary R k X⟫ =
      ∑ j : Fin 2 × Fin 4, probeSlots R f (k,j)*standardized X (k,j) := by
  have ht' : (ℝ ∙ phaseVector k)ᗮ.starProjection (f k)=f k :=
    Submodule.starProjection_eq_self_iff.mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ht k))
  rw [boundary,boundaryVector,real_inner_smul_right,real_inner_smul_right,
    ←Submodule.inner_starProjection_left_eq_right,ht',frequency_norm,Fintype.sum_prod_type,
    Finset.sum_eq_single (0:Fin 2)]
  · simp only [probeSlots,if_true,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,
      PiLp.toLp_apply,Finset.mul_sum,standardized,slot]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro j _ hj
    simp [probeSlots,hj]
  · simp

end UV.SlabPhoton.Harmonics

end

/-! The L² observable is the limit of readings of the actual unsampled boundary Fourier coefficients. Centering is with respect to the tilted expectation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R a m : ℝ} (hr : 0<R) (hR : 1≤R) (ha : 0<a) (hm : 0<m) (e : ℝ) {f : Probe}
def rectangle (s : Finset MeanZeroMode) := s ×ˢ (Finset.univ : Finset (Fin 2 × Fin 4))
def blockRead (R : ℝ) (f : Probe) (s : Finset MeanZeroMode) :=
  ∑ i∈rectangle s, summand normalized_law (probeSlots R f) i

theorem rectangle_grows : Tendsto rectangle atTop atTop := by
  classical
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs
  intro i hi
  exact Finset.mem_product.mpr ⟨hs (Finset.mem_image_of_mem Prod.fst hi),Finset.mem_univ _⟩

theorem identify_test (R : ℝ) (ht : Transverse f) (s : Finset MeanZeroMode) :
    ⇑(blockRead R f s) =ᵐ[commonGaussian 4]
      fun X => ∑ k∈s,⟪f k,boundary R k X⟫ := by
  apply (partial_ae normalized_law (probeSlots R f) (rectangle s)).trans
  refine ae_of_all _ fun X => ?_
  simp only [cylinder,rectangle,Finset.sum_product,projected_read ht]

include hr in
theorem physical_observable (hf : Summable (normPrice R f)) :
    Tendsto (blockRead R f) atTop (𝓝 (smeared R f)) :=
  (summand_summable normalized_law _ (gaussian_price hr hf).1).hasSum.comp rectangle_grows

def susceptibility (hr : 0<R) (ha : 0<a) (m e : ℝ) (f : Probe) :=
  variance (commonGaussian 4) (exactWeight hr ha e m) (smeared R f)

include hR in
theorem full_readout (ht : Transverse f) (hf : Summable (normPrice R f)) :
    Tendsto (fun s => variance (commonGaussian 4) (exactWeight hr ha e m)
      (fun X => ∑ k∈s,⟪f k,boundary R k X⟫)) atTop (𝓝 (susceptibility hr ha m e f)) := by
  have h := (variance_cont (actual_meas hr hR ha e m) (exact_dom hr ha e m)).tendsto
    (smeared R f)
  exact (h.comp (physical_observable hr hf)).congr
    (fun s => variance_ae _ (identify_test R ht s))

include hR in
theorem uniform_form (hf : Summable (normPrice R f)) :
    Between (coefficient a hm*e^2) (inverseMaxwell R f) (susceptibility hr ha m e f) := by
  obtain ⟨hs,he⟩ := gaussian_price hr hf
  rw [←he]
  exact comparison hr hR ha hm e _ hs

end UV.SlabPhoton.Harmonics

end

/-! Every normalized transverse polarization, including the first nonzero momentum of arbitrarily large tori, is measured on the unsampled field. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R a m : ℝ} (hr : 0<R) (hR : 1≤R) (ha : 0<a) (hm : 0<m) (e : ℝ)
    (k : MeanZeroMode) (u : UnitVector V)
def monochrome (k : MeanZeroMode) (u : UnitVector V) : Probe :=
  fun l => if l=k then u.val else 0

theorem monochrome_t (ht : ⟪phaseVector k,u.val⟫=0) : Transverse (monochrome k u) := by
  intro l
  by_cases h : l=k
  · subst l;simpa [monochrome] using ht
  simp [monochrome,h]

theorem mono_price (R : ℝ) :
    Summable (normPrice R (monochrome k u)) ∧
    inverseMaxwell R (monochrome k u)=1/‖momentum R k‖^2 := by
  have h (l) (hl : l≠k) : normPrice R (monochrome k u) l=0 :=
    by simp [normPrice,monochrome,hl]
  have ht := hasSum_single k h
  exact ⟨ht.summable,ht.tsum_eq.trans (by simp [monochrome,normPrice,u.property])⟩

include hR in
theorem mode_susceptibility (ht : ⟪phaseVector k,u.val⟫=0) :
    susceptibility hr ha m e (monochrome k u) =
    variance (commonGaussian 4) (exactWeight hr ha e m)
      (fun X => ⟪u.val,boundary R k X⟫) := by
  have h := full_readout (m:=m) hr hR ha e (monochrome_t k u ht) (mono_price k u R).1
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({k}:Finset MeanZeroMode)] with s hs
  have hk : k∈s := hs (Finset.mem_singleton_self _)
  congr 1
  funext X
  rw [Finset.sum_eq_single_of_mem k hk]
  · simp [monochrome]
  · intro j _ hj
    simp [monochrome,hj]

include hR
theorem mode_bound (ht : ⟪phaseVector k,u.val⟫=0) :
    Between (coefficient a hm*e^2) (1/‖momentum R k‖^2)
      (variance (commonGaussian 4) (exactWeight hr ha e m)
        (fun X => ⟪u.val,boundary R k X⟫)) := by
  rw [←mode_susceptibility (m:=m) hr hR ha e k u ht,← (mono_price k u R).2]
  exact uniform_form hr hR ha hm e (mono_price k u R).1

theorem first_mode (hk : latticeFrequency k=1) (ht : ⟪phaseVector k,u.val⟫=0) :
    Between (coefficient a hm*e^2) (R^2)
      (variance (commonGaussian 4) (exactWeight hr ha e m)
        (fun X => ⟪u.val,boundary R k X⟫)) := by
  simpa only [momentum_norm hr,hk,one_div,inv_pow,inv_inv] using
    mode_bound hr hR ha hm e k u ht

end UV.SlabPhoton.Harmonics

end

/-! The Fourier multiplier in inverseMaxwell is computed from the physical negative Laplacian on each normalized real mode, using the four unit coordinate axes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R : ℝ} (hr : 0<R) (k : MeanZeroMode) (x : V) (j : Fin 4)
def along (x : V) (j : Fin 4) (t : ℝ) := x+t • (osAxis j).val
def axisSlope (f : V → ℝ) (j : Fin 4) (x : V) := deriv (fun t => f (along x j t)) 0
def negativeLaplacian (f : V → ℝ) (x : V) := -∑ j,axisSlope (axisSlope f j) j x

theorem mode_along (t : ℝ) :
    mode hr k (along x j t) =
      cos (t * momentum R k j) * mode hr k x -
      sin (t * momentum R k j) * mode hr (mate k) x := by
  have he : turn R (t • (osAxis j).val) k=t*momentum R k j := by
    change ⟪phaseVector k,R⁻¹ • t • (osAxis j).val⟫=_
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm,axis_read,
      momentum,PiLp.smul_apply,smul_eq_mul]
    ring
  have h := sideband R k x (t • (osAxis j).val)
  rw [horizontal,vertical,he] at h
  unfold mode along
  rw [eq_add_of_sub_eq h]
  ring

theorem axis_mode :
    HasDerivAt (fun t => mode hr k (along x j t))
      (-(momentum R k j)*mode hr (mate k) x) 0 := by
  have ht := (hasDerivAt_id' (0:ℝ)).mul_const (momentum R k j)
  simp_rw [mode_along]
  simpa only [one_mul,zero_mul,Real.sin_zero,Real.cos_zero,neg_zero,zero_sub,neg_mul] using
    (ht.cos.mul_const (mode hr k x)).sub (ht.sin.mul_const (mode hr (mate k) x))

theorem axis_second :
    axisSlope (axisSlope (mode hr k) j) j x = -(momentum R k j)^2 * mode hr k x := by
  have hi : axisSlope (mode hr k) j = fun y => -(momentum R k j)*mode hr (mate k) y :=
    funext fun y => (axis_mode hr k y j).deriv
  have hm : mate (mate k) = k := Subtype.ext (neg_neg _)
  have hn : momentum R (mate k) j = -momentum R k j := by
    simp [momentum,mate,phaseVector]
  rw [hi,axisSlope,((axis_mode hr (mate k) x j).const_mul (-(momentum R k j))).deriv,hm,hn]
  ring

theorem eigenvalue :
    negativeLaplacian (mode hr k) x = ‖momentum R k‖^2 * mode hr k x := by
  simp only [negativeLaplacian,axis_second,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,
    sq_abs,neg_mul,Finset.sum_neg_distrib,neg_neg,Finset.sum_mul]

def fundamental : MeanZeroMode :=
  ⟨![1,0,0,0],by intro h;have h0 := congrFun h 0;norm_num at h0⟩

theorem fundamental_frequency : latticeFrequency fundamental=1 := by
  norm_num [latticeFrequency,fundamental,Fin.sum_univ_succ]

theorem fundamental_transverse :
    ⟪phaseVector fundamental,(osAxis 1).val⟫=0 := by
  rw [real_inner_comm,axis_read]
  simp [fundamental,phaseVector]

end UV.SlabPhoton.Harmonics

end

/-! Both real-charge theorems in quadratic form. The one coefficient is fixed before R, e, the background or the probe. The ordinary determinant remains unexpanded. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


open scoped Matrix.Norms.L2Operator
def Assertion (a m : ℝ) (ha : 0<a) (C : ℝ) :=
  ∀ R : ℝ, ∀ hr : 0<R, 1≤R → ∀ e : ℝ,
    (∀ f : Probe, Transverse f → Summable (fun k => ‖f k‖^2) →
      Between (C*e^2) (inverseMaxwell R f) (susceptibility hr ha m e f) ∧
      Tendsto (fun s => variance (commonGaussian 4) (exactWeight hr ha e m)
        (fun X => ∑ k∈s,⟪f k,boundary R k X⟫)) atTop (𝓝 (susceptibility hr ha m e f))) ∧
    (∀ (k : MeanZeroMode) (u : UnitVector V), ⟪phaseVector k,u.val⟫=0 →
      Between (C*e^2) (1/‖momentum R k‖^2)
        (variance (commonGaussian 4) (exactWeight hr ha e m)
          (fun X => ⟪u.val,boundary R k X⟫))) ∧
    Between (C*e^2) (R^2)
      (variance (commonGaussian 4) (exactWeight hr ha e m)
        (fun X => ⟪(osAxis 1).val,boundary R fundamental X⟫))

theorem all_positive_mass {a m : ℝ} (ha : 0<a) (hm : 0<m) :
    ∃ C : ℝ,0<C ∧ Assertion a m ha C := by
  refine ⟨coefficient a hm,coeff_pos hm,?_⟩
  intro R hr hR e
  exact ⟨fun _ ht hf =>
    ⟨uniform_form hr hR ha hm e (finite_free hr hf),
      full_readout hr hR ha e ht (finite_free hr hf)⟩,
    mode_bound hr hR ha hm e,
    first_mode hr hR ha hm e fundamental (osAxis 1) fundamental_frequency
      fundamental_transverse⟩

theorem fixed_real_charge {a m : ℝ} (ha : 0<a)
    (hm : (∫ z, ‖spinKernel a z‖) < m) :
    Integrable (fun z => ‖spinKernel a z‖) ∧
    (∫ z,‖spinKernel a z‖)=3*sqrt π/(4*a) ∧
    ∃ C : ℝ,0<C ∧ Assertion a m ha C :=
  ⟨(mass_identity ha).1,(mass_identity ha).2,
    all_positive_mass ha ((integral_nonneg fun z => norm_nonneg (spinKernel a z)).trans_lt hm)⟩

end UV.SlabPhoton.Harmonics

end

