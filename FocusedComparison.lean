import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Time-dependent off-diagonal hopping on one polarized pair. Construct the incoming column by a convergent ordered expansion without assuming small hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

abbrev Pair := ℂ × ℂ

def drive (m : ℝ) (w : ℂ) : Pair →ₗ[ℂ] Pair where
  toFun z := (-m*z.1+w*z.2,conj w*z.1+m*z.2)
  map_add' x y := by apply Prod.ext <;> simp [mul_add] <;> ring
  map_smul' c x := by
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; all_goals ring

theorem velocity (m : ℝ) (w : ℂ) (z : Pair) :
    ‖drive m w z‖ ≤ (|m|+‖w‖)*‖z‖ := by
  have a := norm_fst_le z
  have b := norm_snd_le z
  rw [add_mul,Prod.norm_def]
  apply max_le
  · refine (norm_add_le (-((m:ℂ))*z.1) (w*z.2)).trans ?_
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left a (abs_nonneg _))
      (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  · refine (norm_add_le (conj w*z.1) ((m:ℂ)*z.2)).trans ?_
    rw [norm_mul,RCLike.norm_conj,norm_mul,Complex.norm_real,Real.norm_eq_abs,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left b (abs_nonneg _))
      (mul_le_mul_of_nonneg_left a (norm_nonneg _))

theorem driven {V : ℝ→ℂ} {Z : ℝ→Pair} (m : ℝ) (v : Continuous V) (z : Continuous Z) :
    Continuous (fun s=>drive m (V s) (Z s)) :=
  ((continuous_const.mul z.fst).add (v.mul z.snd)).prodMk
    (((continuous_star.comp v).mul z.fst).add (continuous_const.mul z.snd))

variable (m : ℝ) (V : ℝ→ℂ)

def iter : ℕ→ℝ→Pair
  | 0, _ => (0,1)
  | n+1,t => ∫ s in (0:ℝ)..t,drive m (V s) (iter n s)

theorem iter_ct (v : Continuous V) (n : ℕ) : Continuous (iter m V n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact intervalIntegral.continuous_primitive (fun a b => (driven m v ih).intervalIntegrable a b) 0

def lump (C : ℝ) (n : ℕ) (t : ℝ) := (C*t)^n/(n.factorial:ℝ)

theorem next_lump (C : ℝ) (n : ℕ) (t : ℝ) :
    (∫ s in (0:ℝ)..t,C*lump C n s)=lump C (n+1) t := by
  simp only [lump,mul_pow]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero n),sub_zero,
    Nat.factorial_succ]
  push_cast
  rw [div_mul_eq_div_div]
  ring

end Flow

end UV.OpticalMoment

end

/-! Factorial control on every bounded time interval, also for the reversed and complex-phase hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m C R t : ℝ} {V : ℝ→ℂ}

theorem majorant_step {F : ℝ→Pair} {n : ℕ} (hc : 0≤C)
    (bound : ∀ s, |s|≤R → ‖F s‖≤C*lump C n |s|) (ht : |t|≤R) :
    ‖∫ s in (0:ℝ)..t,F s‖ ≤ lump C (n+1) |t| := by
  rw [←next_lump]
  have i : IntervalIntegrable (fun s=>C*lump C n s) volume 0 |t| :=
    (show Continuous (fun s=>C*lump C n s) from by unfold lump; fun_prop).intervalIntegrable _ _
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p] at i ht ⊢
    refine intervalIntegral.norm_integral_le_of_norm_le p ?_ i
    exact ae_of_all _ fun s hs=>by
      have h := abs_of_pos hs.1
      simpa only [h] using bound s (h.trans_le (hs.2.trans ht))
  · have e : (∫ s in (0:ℝ)..t,F s) = -(∫ s in (0:ℝ)..|t|,F (-s)) := by
      rw [intervalIntegral.integral_comp_neg,abs_of_nonpos p,neg_neg,neg_zero,
        intervalIntegral.integral_symm]
    rw [e,norm_neg]
    refine intervalIntegral.norm_integral_le_of_norm_le (abs_nonneg _) ?_ i
    exact ae_of_all _ fun s hs=>by
      have h : |-s|=s := (abs_neg _).trans (abs_of_pos hs.1)
      simpa only [h] using bound (-s) (h.trans_le (hs.2.trans ht))

theorem iter_bound (hc : 0≤C) (b : ∀ s,|s|≤R → |m|+‖V s‖≤C) (n : ℕ) :
    ∀ t,|t|≤R → ‖iter m V n t‖ ≤ lump C n |t| := by
  induction n with
  | zero =>
    intro t _
    simp [iter,lump,Prod.norm_def]
  | succ n ih =>
    intro t ht
    rw [iter]
    refine majorant_step hc (fun s hs=>?_) ht
    exact (velocity ..).trans (mul_le_mul (b s hs) (ih s hs) (norm_nonneg _) hc)

theorem iter_disk (hc : 0≤C) (b : ∀ s,|s|≤R → |m|+‖V s‖≤C) (n : ℕ)
    (ht : |t|≤R) : ‖iter m V n t‖ ≤ lump C n R := by
  apply (iter_bound hc b n t ht).trans
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left ht hc) _) (by positivity)

theorem disk_bound (m : ℝ) (v : Continuous V) (R : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ s,|s|≤R → |m|+‖V s‖≤C := by
  obtain ⟨B,h⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_bound_of_continuousOn v.continuousOn
  exact ⟨|m|+|B|,by positivity,fun s hs =>
    add_le_add le_rfl ((h s (abs_le.mp hs)).trans (le_abs_self _))⟩

def series (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := ∑' n,iter m V n t

theorem series_sum (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasSum (fun n=>iter m V n t) (series m V t) := by
  obtain ⟨C,h,b⟩ := disk_bound m v |t|
  exact ((Real.summable_pow_div_factorial (C*|t|)).of_norm_bounded
    (fun n=>iter_disk h b n le_rfl)).hasSum

theorem series_ct (m : ℝ) (v : Continuous V) : Continuous (series m V) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨C,h,b⟩ := disk_bound m v (|t|+1)
  have a : ContinuousOn (series m V) (Icc (-(|t|+1)) (|t|+1)) :=
    continuousOn_tsum (fun n=>(iter_ct m V v n).continuousOn)
      (Real.summable_pow_div_factorial (C*(|t|+1)))
      (fun n _ hs=>iter_disk h b n (abs_le.mpr hs))
  exact a.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))

end Flow

end UV.OpticalMoment

end

/-! The incoming transfer solves the exact carrier equation with the occupied onsite initial condition. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable (m : ℝ) {V : ℝ→ℂ}

theorem series_fixed (v : Continuous V) (t : ℝ) :
    series m V t = ((0,1):Pair) + ∫ s in (0:ℝ)..t,drive m (V s) (series m V s) := by
  obtain ⟨C,h,b⟩ := disk_bound m v |t|
  have a : ∀ s∈uIoc 0 t,|s|≤|t| := by
    intro s hs
    rcases le_total 0 t with p|p
    · rw [uIoc_of_le p] at hs
      rw [abs_of_nonneg p,abs_of_pos hs.1]
      exact hs.2
    · rw [uIoc_of_ge p] at hs
      rw [abs_of_nonpos hs.2,abs_of_nonpos p]
      exact neg_le_neg hs.1.le
  let f (n : ℕ) (s : ℝ) := drive m (V s) (iter m V n s)
  have lim : HasSum (fun n => iter m V (n+1) t)
      (∫ s in (0:ℝ)..t,drive m (V s) (series m V s)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F:=f) (f:=fun s=>drive m (V s) (series m V s))
      (fun n _=>C*lump C n |t|) (fun n=>(driven m v (iter_ct m V v n)).aestronglyMeasurable)
      (fun n=>ae_of_all _ fun s hs=>?_) (ae_of_all _ fun s _=>?_) intervalIntegrable_const
      (ae_of_all _ fun s _=>?_)
    · exact (velocity ..).trans (mul_le_mul (b s (a s hs)) (iter_disk h b n (a s hs)) (norm_nonneg _) h)
    · exact (Real.summable_pow_div_factorial (C*|t|)).mul_left C
    · exact (series_sum m v s).mapL (drive m (V s)).toContinuousLinearMap
  have hsum := (series_sum m v t).summable
  rw [series,hsum.tsum_eq_zero_add,lim.tsum_eq]
  rfl

theorem series_zero (v : Continuous V) : series m V 0=(0,1) := by
  rw [series_fixed m v,intervalIntegral.integral_same,add_zero]

theorem series_deriv (v : Continuous V) (t : ℝ) :
    HasDerivAt (series m V) (drive m (V t) (series m V t)) t := by
  have h := driven m v (series_ct m v)
  have g := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have e : series m V = fun u=> ((0,1):Pair) + ∫ s in (0:ℝ)..u,drive m (V s) (series m V s) :=
    funext (series_fixed m v)
  exact (g.const_add ((0,1):Pair)).congr_of_eventuallyEq (.of_forall fun s=>congrFun e s)

def x (V : ℝ→ℂ) (t : ℝ) := (series m V t).1
def y (V : ℝ→ℂ) (t : ℝ) := (series m V t).2

theorem x_zero (v : Continuous V) : x m V 0=0 := by rw [x,series_zero m v]
theorem y_zero (v : Continuous V) : y m V 0=1 := by rw [y,series_zero m v]

theorem dx (v : Continuous V) (t : ℝ) :
    HasDerivAt (x m V) (-m*x m V t+V t*y m V t) t :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (series_deriv m v t)

theorem dy (v : Continuous V) (t : ℝ) :
    HasDerivAt (y m V) (conj (V t)*x m V t+m*y m V t) t :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (series_deriv m v t)

end Flow

end UV.OpticalMoment

end

/-! The indefinite onsite flux is strictly positive along every incoming column, even with a varying angular character. Removing the free onsite exponential still leaves a positive lower bound. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m : ℝ} {V : ℝ→ℂ}

def flux (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := ‖y m V t‖^2-‖x m V t‖^2
def mass (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := ‖y m V t‖^2+‖x m V t‖^2
def off (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := (V t*y m V t*conj (x m V t)).re

theorem sq_derivative {f : ℝ→ℂ} {z : ℂ} {t : ℝ} (h : HasDerivAt f z t) :
    HasDerivAt (fun s=>‖f s‖^2) (2*(z*conj (f t)).re) t := by
  have a := h.norm_sq
  change HasDerivAt _ (2*⟪f t,z⟫_ℝ) t at a
  exact a

theorem dx2 (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (fun s=>‖x m V s‖^2)
      (2*(-m*‖x m V t‖^2 + off m V t)) t := by
  convert sq_derivative (dx m v t) using 1
  simp only [off,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem dy2 (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (fun s=>‖y m V s‖^2)
      (2*(m*‖y m V t‖^2 + off m V t)) t := by
  convert sq_derivative (dy m v t) using 1
  simp only [off,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

theorem dflux (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (flux m V) (2*m*mass m V t) t := by
  convert (dy2 m v t).sub (dx2 m v t) using 1
  unfold mass
  ring

theorem dmass (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (mass m V) (2*m*flux m V t+4*off m V t) t := by
  convert (dy2 m v t).add (dx2 m v t) using 1
  unfold flux
  ring

theorem flux_mono (hm : 0<m) (v : Continuous V) : Monotone (flux m V) :=
  monotone_of_hasDerivAt_nonneg (dflux m v) fun t =>
    mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem flux_one (hm : 0<m) (v : Continuous V) {t : ℝ} (ht : 0≤t) :
    1≤flux m V t := by
  have a := flux_mono hm v ht
  simpa only [show flux m V 0=1 by simp [flux,x_zero m v,y_zero m v]] using a

theorem separation (hm : 0<m) (v : Continuous V) {t : ℝ} (ht : 0≤t) :
    ‖x m V t‖<‖y m V t‖ := by
  have a:=flux_one hm v ht
  unfold flux at a
  nlinarith only [a,norm_nonneg (x m V t),norm_nonneg (y m V t)]

theorem flux_grows (hm : 0<m) (v : Continuous V) :
    Monotone (fun t=>exp (-(2*m*t))*flux m V t) := by
  apply monotone_of_hasDerivAt_nonneg (fun t=>
    ((((hasDerivAt_id' t).const_mul (2*m)).neg).exp).mul (dflux m v t))
  intro t
  change 0 ≤ exp (-(2*m*t)) * (-(2*m*1)) * flux m V t +
    exp (-(2*m*t)) * (2*m*mass m V t)
  unfold flux mass
  nlinarith only [mul_nonneg (mul_nonneg (exp_nonneg (-(2*m*t))) hm.le) (sq_nonneg ‖x m V t‖)]

theorem normalized_lower (hm : 0<m) (v : Continuous V) {t : ℝ} (ht : 0≤t) :
    1 ≤ exp (-(m*t))*‖y m V t‖ := by
  have a := flux_grows hm v ht
  have e : flux m V 0=1 := by simp [flux,x_zero m v,y_zero m v]
  rw [e,mul_zero,neg_zero,exp_zero,mul_one] at a
  have z : 1≤(exp (-(m*t))*‖y m V t‖)^2 := by
    rw [mul_pow,sq (exp _),←exp_add,show -(m*t)+ -(m*t)=-(2*m*t) by ring]
    exact a.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (exp_nonneg _))
  nlinarith only [z,mul_nonneg (exp_nonneg (-(m*t))) (norm_nonneg (y m V t))]

end Flow

end UV.OpticalMoment

end

