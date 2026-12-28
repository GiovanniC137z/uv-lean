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
  ⟨le_of_tendsto_of_tendsto (hb.div_const _) hc (h.mono fun i hi => hi.1),
    fun hd => le_of_tendsto_of_tendsto hc (hb.div_const _) (h.mono fun i hi => hi.2 hd)⟩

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

