import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-! Independent photon variables. All the rearrangements here are Tonelli statements, including the intermediate steps before any integrated estimate has been proved. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

open MeasureTheory.Measure

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

abbrev tuples (μ : Measure X) (n : ℕ) := Measure.pi (fun _ : Fin n=>μ)

theorem factors_m (f : Fin n→X→ℝ≥0∞) (h : ∀ i,Measurable (f i)) :
    Measurable (fun z : Fin n→X=>∏ i,f i (z i)) :=
  Finset.measurable_prod _ fun i _=>(h i).comp (measurable_pi_apply i)

theorem independent (μ : Measure X) [SigmaFinite μ] (f : Fin n→X→ℝ≥0∞)
    (h : ∀ i,Measurable (f i)) :
    (∫⁻ z,∏ i,f i (z i) ∂tuples μ n) = ∏ i,∫⁻ x,f i x ∂μ := by
  induction n with
  | zero => simp [tuples,Measure.pi_empty_univ]
  | succ n ih =>
    let g (i : Fin n) := f i.succ
    have m:=factors_m g (fun i=>h i.succ)
    have a := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>μ) 0).symm
    calc
      _ = ∫⁻ u,f 0 u.1*(∏ i,g i (u.2 i)) ∂μ.prod (tuples μ n) := by
        unfold tuples
        rw [←a.map_eq,lintegral_map (factors_m f h) a.measurable]
        apply lintegral_congr
        intro z
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
          Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,
          Fin.cons_zero]
        rfl
      _ = _ := by
        rw [lintegral_prod_mul (h 0).aemeasurable m.aemeasurable,ih g (fun i=>h _),Fin.prod_univ_succ]

theorem square_control {a b c : ℝ≥0∞} (h : a^2 ≤ b*c) : a ≤ b+c := by
  rcases le_total b c with p|p
  · have j : a ≤ c := by
      apply (ENNReal.pow_le_pow_left_iff (by decide : 2≠0)).mp
      rw [sq c]
      exact h.trans (mul_le_mul' p le_rfl)
    exact j.trans (le_add_of_nonneg_left (by simp))
  · have j : a ≤ b := by
      apply (ENNReal.pow_le_pow_left_iff (by decide : 2≠0)).mp
      rw [sq b]
      exact h.trans (mul_le_mul' le_rfl p)
    exact j.trans (le_add_of_nonneg_right (by simp))

end Product

end UV.OpticalMoment

end

/-! Two-sided bounds before integrating a shared parameter. The elementary polarization estimate works without any preliminary finiteness assumptions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

theorem pair_payment {u v a b c d : ℝ≥0∞} (h : u^2≤a*b) (k : v^2≤c*d) :
    u*v≤a*d+b*c := by
  apply square_control
  rw [mul_pow]
  exact (mul_le_mul' h k).trans_eq (by ac_rfl)

theorem integrated_pair (μ : Measure X) [SFinite μ] {u a b : X→ℝ≥0∞}
    (m : Measurable u) (p : Measurable a) (q : Measurable b) (h : ∀ x,u x^2≤a x*b x) :
    (∫⁻ x,u x ∂μ)^2 ≤ 2*((∫⁻ x,a x ∂μ)*(∫⁻ x,b x ∂μ)) := by
  rw [sq,←lintegral_prod_mul m.aemeasurable m.aemeasurable]
  calc
    _ ≤ ∫⁻ z,a z.1*b z.2+b z.1*a z.2 ∂μ.prod μ :=
      lintegral_mono fun z=>pair_payment (h z.1) (h z.2)
    _ = _ := by
      rw [lintegral_add_left ((p.comp measurable_fst).mul (q.comp measurable_snd)),
        lintegral_prod_mul p.aemeasurable q.aemeasurable,
        lintegral_prod_mul q.aemeasurable p.aemeasurable,two_mul,mul_comm (∫⁻ x,b x ∂μ)]

abbrev Modes (X : Type) (n : ℕ) := Fin n → X

def factors (l : List (Fin n)) (d : Fin n→X→ℝ≥0∞) (z : Modes X n) :=
  (l.map (fun i=>d i (z i))).prod

def exactList (l : List (Fin n)) : Prop := l.Perm (List.ofFn id)

theorem factors_full {l : List (Fin n)} (h : exactList l) (d : Fin n→X→ℝ≥0∞)
    (z : Modes X n) : factors l d z=∏ i,d i (z i) := by
  rw [factors,(List.Perm.map _ h).prod_eq,List.map_ofFn,List.prod_ofFn]
  rfl

theorem factors_append (l k : List (Fin n)) (d : Fin n→X→ℝ≥0∞) (z : Modes X n) :
    factors (l++k) d z=factors l d z*factors k d z := by simp [factors]

theorem factors_agree (l : List (Fin n)) {d e : Fin n→X→ℝ≥0∞}
    (h : ∀ i∈l,d i=e i) (z : Modes X n) : factors l d z=factors l e z := by
  unfold factors
  congr 1
  exact List.map_congr_left fun i hi=>by rw [h i hi]

end Product

end UV.OpticalMoment

end

/-! Mixtures of products of one endpoint per line on one side of the Fourier estimate. A common variable may carry arbitrarily many marks. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

structure Mix (X : Type) [MeasurableSpace X] (n : ℕ) where
  sample : Type
  [ms : MeasurableSpace sample]
  ρ : Measure sample
  [sf : SFinite ρ]
  w : sample → ℝ≥0∞
  u : sample → Modes X n → ℝ≥0∞
  wm : Measurable w
  um : Measurable (Function.uncurry u)

attribute [instance] Mix.ms Mix.sf

namespace Mix

def eval (A : Mix X n) (z : Modes X n) := ∫⁻ x,A.u x z ∂A.ρ

theorem eval_m (A : Mix X n) : Measurable A.eval := A.um.lintegral_prod_left'

def certified (A : Mix X n) (μ : Measure X) (R : ℝ≥0∞) (l : List (Fin n)) (K : ℝ≥0∞) :=
  (∫⁻ x,A.w x ∂A.ρ) ≤ K ∧
  (∀ᵐ x ∂A.ρ,∃ d : Fin n→X→ℝ≥0∞,
    (∀ i∈l,Measurable (d i) ∧ (∫⁻ u,d i u ∂μ)≤R) ∧
    ∀ z,A.u x z=A.w x*factors l d z)

theorem combine {l k : List (Fin n)} (hj : (l++k).Nodup)
    {R : ℝ≥0∞} {d e : Fin n→X→ℝ≥0∞}
    (hd : ∀ i∈l,Measurable (d i) ∧ (∫⁻ u,d i u ∂μ)≤R)
    (he : ∀ i∈k,Measurable (e i) ∧ (∫⁻ u,e i u ∂μ)≤R) :
    ∃ f : Fin n→X→ℝ≥0∞, (∀ i∈l++k,Measurable (f i) ∧ (∫⁻ u,f i u ∂μ)≤R) ∧
      ∀ z,factors (l++k) f z=factors l d z*factors k e z := by
  let f (i : Fin n) := if i∈l then d i else e i
  have a (i) (hi : i∈l) : f i=d i := if_pos hi
  have b (i) (hi : i∈k) : f i=e i :=
    if_neg fun g=>(List.nodup_append.mp hj).2.2 g hi
  refine ⟨f,?_,fun z=>?_⟩
  · intro i h
    rcases List.mem_append.mp h with p|p
    · rw [a _ p]
      exact hd _ p
    · rw [b _ p]
      exact he _ p
  · rw [factors_append,factors_agree _ a,factors_agree _ b]

def pair (A B : Mix X n) : Mix X n where
  sample := A.sample × B.sample
  ρ := A.ρ.prod B.ρ
  w x := A.w x.1*B.w x.2
  u x z := A.u x.1 z*B.u x.2 z
  wm := (A.wm.comp measurable_fst).mul (B.wm.comp measurable_snd)
  um := (A.um.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (B.um.comp (measurable_fst.snd.prodMk measurable_snd))

theorem eval_pair (A B : Mix X n) (z : Modes X n) :
    (A.pair B).eval z=A.eval z*B.eval z :=
  lintegral_prod_mul (A.um.comp (measurable_prodMk_right (y:=z))).aemeasurable
    (B.um.comp (measurable_prodMk_right (y:=z))).aemeasurable

variable {A B : Mix X n} {l k : List (Fin n)} {R K H : ℝ≥0∞}

theorem certified.pair (a : A.certified μ R l K) (b : B.certified μ R k H) (h : (l++k).Nodup) :
    (A.pair B).certified μ R (l++k) (K*H) := by
  refine ⟨(lintegral_prod_mul A.wm.aemeasurable B.wm.aemeasurable).trans_le
    (mul_le_mul' a.1 b.1),?_⟩
  change ∀ᵐ x ∂A.ρ.prod B.ρ, _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a.2,Measure.quasiMeasurePreserving_snd.ae b.2]
    with x hx hy
  obtain ⟨d,hd,ad⟩ := hx
  obtain ⟨e,he,be⟩ := hy
  obtain ⟨f,hf,u⟩ := combine h hd he
  refine ⟨f,hf,fun z=>?_⟩
  change A.u x.1 z*B.u x.2 z=A.w x.1*B.w x.2*_
  rw [ad,be,u,mul_mul_mul_comm]

theorem certified.finish [SigmaFinite μ] (a : A.certified μ R l K) (h : exactList l) :
    (∫⁻ z,A.eval z ∂tuples μ n)≤K*R^n := by
  unfold eval
  rw [←lintegral_prod_symm' _ A.um,lintegral_prod_of_measurable _ A.um]
  refine le_trans ?_ (mul_le_mul' a.1 (le_refl (R^n)))
  rw [←lintegral_mul_const _ A.wm]
  apply lintegral_mono_ae
  filter_upwards [a.2] with x hx
  obtain ⟨d,u,p⟩ := hx
  have c (i : Fin n) : i∈l := (List.Perm.mem_iff h).mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp_rw [p,factors_full h]
  rw [lintegral_const_mul _ (factors_m d (fun i=>(u i (c i)).1)),
    independent μ d (fun i=>(u i (c i)).1)]
  apply mul_le_mul' le_rfl
  simpa using Finset.prod_le_prod' (s:=Finset.univ) (fun i _=>(u i (c i)).2)

end Mix

end Product

end UV.OpticalMoment

end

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

theorem majorant_step {F : ℝ→Pair} {n : ℕ}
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
    refine majorant_step (fun s hs=>?_) ht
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

/-! Joint path, momentum and time measurability for the exact columns. This argument integrates only deterministic ordered times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem moving_window {u v : Ω→ℝ} {F : Ω→ℝ→E}
    (hu : Measurable u) (hv : Measurable v) (h : Measurable (Function.uncurry F)) :
    Measurable (fun q => ∫ t in Ioc (u q) (v q),F q t) := by
  let S := {z : Ω × ℝ | z.2∈Ioc (u z.1) (v z.1)}
  have m : MeasurableSet S :=
    (measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hv.comp measurable_fst))
  have a := (h.indicator m).stronglyMeasurable.integral_prod_right' (ν:=volume)
  convert a.measurable using 1
  funext q
  rw [←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by simp [Set.indicator,S]

theorem moving_integral {u v : Ω→ℝ} {F : Ω→ℝ→E}
    (hu : Measurable u) (hv : Measurable v) (h : Measurable (Function.uncurry F)) :
    Measurable (fun q => ∫ t in u q..v q,F q t) :=
  (moving_window hu hv h).sub (moving_window hv hu h)

variable {V : Ω→ℝ→ℂ} (m : ℝ)
theorem iter_m (mV : Measurable (Function.uncurry V)) (n : ℕ) :
    Measurable (fun z : Ω × ℝ=>iter m (V z.1) n z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let j : (Ω × ℝ) × ℝ → Ω × ℝ := fun z=>(z.1.1,z.2)
    have h : Measurable j := measurable_fst.fst.prodMk measurable_snd
    have b : Measurable (fun z : (Ω × ℝ) × ℝ =>
        drive m (V z.1.1 z.2) (iter m (V z.1.1) n z.2)) :=
      ((measurable_const.mul (ih.comp h).fst).add ((mV.comp h).mul (ih.comp h).snd)).prodMk
        (((continuous_star.measurable.comp (mV.comp h)).mul (ih.comp h).fst).add
          (measurable_const.mul (ih.comp h).snd))
    simp only [iter]
    exact moving_integral (Ω:=Ω × ℝ) (E:=Pair) (v:=Prod.snd) (u:=fun _=>0) (F:=fun z t=>
      drive m (V z.1 t) (iter m (V z.1) n t)) measurable_const measurable_snd b

theorem series_m (mV : Measurable (Function.uncurry V)) (c : ∀ q,Continuous (V q)) :
    Measurable (fun z : Ω × ℝ=>series m (V z.1) z.2) :=
  measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ))
    (fun s => Finset.measurable_sum s (fun n _ => iter_m m mV n))
    (tendsto_pi_nhds.mpr fun z => series_sum m (c z.1) z.2)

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
  dsimp only at a
  rw [e,mul_zero,neg_zero,exp_zero,mul_one] at a
  have z : 1≤(exp (-(m*t))*‖y m V t‖)^2 := by
    rw [mul_pow,sq (exp _),←exp_add,show -(m*t)+ -(m*t)=-(2*m*t) by ring]
    exact a.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (exp_nonneg _))
  nlinarith only [z,mul_nonneg (exp_nonneg (-(m*t))) (norm_nonneg (y m V t))]

end Flow

end UV.OpticalMoment

end

/-! Control the cone aperture by the time integral of the squared hopping. In particular there is no path minimum in this estimate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m t : ℝ}

theorem flow_quant {f : ℝ→ℝ} (h : ∀ t,0≤t → ∃ a≤0,HasDerivAt f a t) :
    AntitoneOn f (Ici 0) := by
  have u (t : ℝ) (p : t∈Ici (0:ℝ)) : DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
    obtain ⟨a,ha,hd⟩ := h t p
    exact ⟨hd.differentiableAt,hd.deriv.trans_le ha⟩
  exact antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht=>(u t ht).1.continuousAt.continuousWithinAt)
    (fun t ht=>(u t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht=>(u t (interior_subset ht)).2)

def accum (V : ℝ→ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t,‖V s‖^2

theorem accum_d (v : Continuous V) (t : ℝ) : HasDerivAt (accum V) (‖V t‖^2) t :=
  intervalIntegral.integral_hasDerivAt_right ((v.norm.pow 2).intervalIntegrable 0 t)
    (v.norm.pow 2).stronglyMeasurable.stronglyMeasurableAtFilter (v.norm.pow 2).continuousAt

theorem accum_mono (v : Continuous V) : Monotone (accum V) :=
  monotone_of_hasDerivAt_nonneg (accum_d v) fun _ => sq_nonneg _

theorem accum_nn (V : ℝ→ℂ) (ht : 0≤t) : 0≤accum V t :=
  intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _

theorem off_le (m : ℝ) (V : ℝ→ℂ) (t : ℝ) :
    off m V t ≤ ‖V t‖*‖y m V t‖*‖x m V t‖ := by
  unfold off
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_conj])

theorem quotient_slope {a b u c j : ℝ} (hm : 0<m) (hj : 0<j) (e : j=b^2-a^2)
    (hc : c≤u*b*a) :
    4*m * ((2*(-m*a^2+c)*j - a^2*(2*m*(b^2+a^2)))/j^2) - u^2 ≤ 0 := by
  rw [sub_nonpos,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hj)]
  have h := mul_le_mul_of_nonneg_right hc (show 0≤8*m*j by positivity)
  have k := sq_nonneg (4*m*a*b-u*j)
  nlinarith only [h,k,congrArg (fun z=>8*m^2*a^2*z) e]

theorem aperture (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    4*m*(‖x m V t‖^2/flux m V t) ≤ accum V t := by
  let f (s : ℝ) := 4*m*(‖x m V s‖^2/flux m V s)-accum V s
  have h : AntitoneOn f (Ici 0) := by
    apply flow_quant
    intro s hs
    have j := zero_lt_one.trans_le (flux_one hm v hs)
    refine ⟨_,?_,(((dx2 m v s).div (dflux m v s) j.ne').const_mul (4*m)).sub (accum_d v s)⟩
    exact quotient_slope hm j rfl (off_le ..)
  have a := h (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have z : f 0=0 := by simp [f,x_zero m v,accum]
  exact sub_nonpos.mp (a.trans_eq z)

def expense (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := 1+accum V t/(4*m)

theorem expense_pos (hm : 0<m) (V : ℝ→ℂ) (ht : 0≤t) : 0<expense m V t := by
  have p:=accum_nn V ht
  unfold expense
  positivity

theorem y_budget (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    ‖y m V t‖^2≤expense m V t*flux m V t := by
  have p:=zero_lt_one.trans_le (flux_one hm v ht)
  have a:=aperture hm v ht
  rw [←mul_div_assoc,div_le_iff₀ p] at a
  rw [expense,add_mul,one_mul]
  have b : ‖y m V t‖^2=flux m V t+‖x m V t‖^2 := by simp [flux]
  rw [b,add_le_add_iff_left,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_comm ..).trans_le a

end Flow

end UV.OpticalMoment

end

/-! The occupied diagonal determinant divided by the onsite vacuum. The modulus is bounded below by one and above by the exponential of the actual integrated symbol. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m t : ℝ}

def area (V : ℝ→ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t,‖V s‖

theorem area_d (v : Continuous V) (t : ℝ) : HasDerivAt (area V) ‖V t‖ t :=
  intervalIntegral.integral_hasDerivAt_right (v.norm.intervalIntegrable 0 t)
    v.norm.stronglyMeasurable.stronglyMeasurableAtFilter v.norm.continuousAt

theorem mass_ge (hm : 0<m) (v : Continuous V) (ht : 0≤t) : 1≤mass m V t :=
  (flux_one hm v ht).trans ((sub_le_self _ (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _)))

theorem slope_bound (hm : 0<m) (V : ℝ→ℂ) (t : ℝ) :
    2*m*flux m V t+4*off m V t ≤ 2*(m+‖V t‖)*mass m V t := by
  have a:=off_le m V t
  unfold flux mass
  nlinarith only [a,mul_nonneg hm.le (sq_nonneg ‖x m V t‖),
    mul_nonneg (norm_nonneg (V t)) (sq_nonneg (‖y m V t‖-‖x m V t‖))]

theorem growth (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    mass m V t ≤ exp (2*(m*t+area V t)) := by
  let G (s : ℝ) := Real.log (mass m V s) - 2*(m*s+area V s)
  have h : AntitoneOn G (Ici 0) := by
    apply flow_quant
    intro s hs
    have p:=zero_lt_one.trans_le (mass_ge hm v hs)
    refine ⟨_,?_,((dmass m v s).log p.ne').sub
      ((((hasDerivAt_id' s).const_mul m).add (area_d v s)).const_mul 2)⟩
    rw [sub_nonpos,div_le_iff₀ p,mul_one]
    exact slope_bound hm V s
  have e : G 0 = 0 := by simp [G,mass,area,x_zero m v,y_zero m v]
  exact (Real.log_le_iff_le_exp (zero_lt_one.trans_le (mass_ge hm v ht))).mp
    (sub_nonpos.mp ((h (mem_Ici.mpr le_rfl) ht ht).trans_eq e))

def diagonal (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := (exp (-(m*t)):ℂ)*y m V t

theorem vacuum_band (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    1≤‖diagonal m V t‖ ∧ ‖diagonal m V t‖≤exp (area V t) := by
  rw [diagonal,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _)]
  refine ⟨normalized_lower hm v ht,?_⟩
  have h : ‖y m V t‖^2 ≤ exp (m*t+area V t)^2 := by
    rw [sq (exp _),←exp_add,←two_mul]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (growth hm v ht)
  have b : ‖y m V t‖ ≤ exp (m*t+area V t) := by
    nlinarith only [h,norm_nonneg (y m V t),exp_nonneg (m*t+area V t)]
  exact (mul_le_mul_of_nonneg_left b (exp_nonneg _)).trans_eq (by rw [←exp_add,neg_add_cancel_left])

end Flow

end UV.OpticalMoment

end

/-! A real hopping profile has a strictly positive onsite-relative diagonal. The sign is fixed at the incoming boundary and the flux excludes a zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

def mirror : Pair →L[ℝ] Pair :=
  (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem mirror_pair (z : Pair) : mirror z=(conj z.1,conj z.2) := rfl
theorem mirror_drive (m : ℝ) {w : ℂ} (h : conj w=w) (z : Pair) :
    mirror (drive m w z)=drive m w (mirror z) := by
  change (conj (-(m:ℂ)*z.1+w*z.2),conj (conj w*z.1+(m:ℂ)*z.2)) =
    (-(m:ℂ)*conj z.1+w*conj z.2,conj w*conj z.1+(m:ℂ)*conj z.2)
  simp only [h,map_add,map_mul,map_neg,Complex.conj_ofReal]

variable {V : ℝ→ℂ} {m t : ℝ}

theorem real_iter (m : ℝ) (v : Continuous V) (h : ∀ s,conj (V s)=V s) (n : ℕ) (t : ℝ) :
    mirror (iter m V n t)=iter m V n t := by
  induction n generalizing t with
  | zero => simp [iter,mirror_pair]
  | succ n ih =>
    rw [iter,←mirror.intervalIntegral_comp_comm ((driven m v (iter_ct m V v n)).intervalIntegrable 0 t)]
    simp_rw [mirror_drive m (h _),ih]

theorem real_y (m : ℝ) (v : Continuous V) (h : ∀ s,conj (V s)=V s) (t : ℝ) :
    ((y m V t).re:ℂ)=y m V t := by
  have a := (series_sum m v t).mapL mirror
  simp_rw [real_iter m v h] at a
  have e := congrArg Prod.snd (a.unique (series_sum m v t))
  change conj (y m V t)=y m V t at e
  have i := congrArg Complex.im e
  rw [Complex.conj_im] at i
  exact Complex.ext rfl (show (0:ℝ)=(y m V t).im by linarith)

theorem diagonal_pos (hm : 0<m) (v : Continuous V) (h : ∀ s,conj (V s)=V s) (ht : 0≤t) :
    1≤(diagonal m V t).re ∧ ((diagonal m V t).re:ℂ)=diagonal m V t := by
  have p : 0<(y m V t).re := by
    by_contra! b
    have c : Continuous (fun s=>(y m V s).re) :=
      Complex.continuous_re.comp (series_ct m v).snd
    obtain ⟨s,hs,e⟩ := intermediate_value_Icc' ht c.continuousOn
      (show 0∈Icc (y m V t).re (y m V 0).re from ⟨b,by simp [y_zero m v]⟩)
    have q:=real_y m v h s
    rw [show (y m V s).re=0 from e,Complex.ofReal_zero] at q
    have u := (norm_nonneg _).trans_lt (separation hm v hs.1)
    rw [←q,norm_zero] at u
    exact lt_irrefl _ u
  have eq : ((exp (-(m*t))*(y m V t).re:ℝ):ℂ)=diagonal m V t := by
    rw [Complex.ofReal_mul,real_y m v h,diagonal]
  have r := normalized_lower hm v ht
  have a : ‖y m V t‖=(y m V t).re := by
    calc
      _ = ‖((y m V t).re:ℂ)‖ := congrArg norm (real_y m v h t).symm
      _ = _ := by rw [Complex.norm_real,Real.norm_of_nonneg p.le]
  rw [a] at r
  rw [←eq,Complex.ofReal_re]
  exact ⟨r,rfl⟩

end Flow

end UV.OpticalMoment

end

/-! Backward column from the empty onsite boundary. The sewing determinant is constant, including at coincident visits. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m T t : ℝ} {V : ℝ→ℂ}

def turn (T : ℝ) (V : ℝ→ℂ) (s : ℝ) := conj (V (T-s))

theorem turn_ct (T : ℝ) (v : Continuous V) : Continuous (turn T V) :=
  continuous_star.comp (v.comp (continuous_const.sub continuous_id))

def a (m T : ℝ) (V : ℝ→ℂ) (s : ℝ) := x m (turn T V) (T-s)
def b (m T : ℝ) (V : ℝ→ℂ) (s : ℝ) := y m (turn T V) (T-s)

theorem da (m T : ℝ) (v : Continuous V) (s : ℝ) :
    HasDerivAt (a m T V) (m*a m T V s-conj (V s)*b m T V s) s := by
  have h := (dx m (turn_ct T v) (T-s)).scomp s ((hasDerivAt_id' s).const_sub T)
  change HasDerivAt (a m T V)
    ((-(1:ℝ)) • (-(m:ℂ)*a m T V s+turn T V (T-s)*b m T V s)) s at h
  have e : turn T V (T-s)=conj (V s) := by rw [turn,sub_sub_cancel]
  rw [e,neg_one_smul,neg_add,neg_mul,neg_neg,←sub_eq_add_neg] at h
  exact h

theorem db (m T : ℝ) (v : Continuous V) (s : ℝ) :
    HasDerivAt (b m T V) (-V s*a m T V s-m*b m T V s) s := by
  have h := (dy m (turn_ct T v) (T-s)).scomp s ((hasDerivAt_id' s).const_sub T)
  change HasDerivAt (b m T V)
    ((-(1:ℝ)) • (conj (turn T V (T-s))*a m T V s+(m:ℂ)*b m T V s)) s at h
  have e : conj (turn T V (T-s))=V s := by rw [turn,sub_sub_cancel,starRingEnd_self_apply]
  rw [e,neg_one_smul,neg_add,←neg_mul,←sub_eq_add_neg] at h
  exact h

def wronskian (m T : ℝ) (V : ℝ→ℂ) (s : ℝ) :=
  x m V s*a m T V s+y m V s*b m T V s

theorem dw (m T : ℝ) (v : Continuous V) (s : ℝ) :
    HasDerivAt (wronskian m T V) 0 s := by
  convert ((dx m v s).mul (da m T v s)).add ((dy m v s).mul (db m T v s)) using 1
  ring

theorem constant_w (m T : ℝ) (v : Continuous V) (s : ℝ) :
    wronskian m T V s=y m V T := by
  have e : wronskian m T V s=wronskian m T V T :=
    is_const_of_deriv_eq_zero (fun u=>(dw m T v u).differentiableAt)
      (fun u=>(dw m T v u).deriv) s T
  rw [e,wronskian,a,b,sub_self,x_zero _ (turn_ct T v),y_zero _ (turn_ct T v),
    mul_zero,mul_one,zero_add]

theorem W_ne (hm : 0<m) (v : Continuous V) (hT : 0≤T) :
    y m V T ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (separation hm v hT))

theorem cost_turn (T : ℝ) (V : ℝ→ℂ) : accum (turn T V) T=accum V T := by
  simp only [accum,turn,Complex.norm_conj]
  rw [intervalIntegral.integral_comp_sub_left (fun s=>‖V s‖^2),sub_self,sub_zero]

end Flow

end UV.OpticalMoment

end

/-! The time-inverted and forward columns keep one incoming normalization. Their Wronskian pays for the product of the two fluxes at any ordered pair of times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m T t s : ℝ} {V : ℝ→ℂ}

theorem cone_product {x y a b : ℂ} (h : ‖x‖≤‖y‖) (k : ‖a‖≤‖b‖) :
    (‖y‖^2-‖x‖^2)*(‖b‖^2-‖a‖^2) ≤ ‖x*a+y*b‖^2 := by
  have n:=sub_nonneg.mpr (mul_le_mul h k (norm_nonneg _) (norm_nonneg _))
  have p : ‖y‖*‖b‖-‖x‖*‖a‖ ≤ ‖x*a+y*b‖ := by
    have u:=norm_sub_norm_le (y*b) (-(x*a))
    rw [norm_neg,sub_neg_eq_add,norm_mul,norm_mul,add_comm] at u
    exact u
  refine le_trans ?_ (pow_le_pow_left₀ n p 2)
  nlinarith only [sq_nonneg (‖x‖*‖b‖-‖y‖*‖a‖)]

theorem separate_flux (hm : 0<m) (v : Continuous V) (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    flux m V s*flux m (turn T V) (T-t)≤‖y m V T‖^2 := by
  have w:=turn_ct T v
  have e:=flux_mono hm v hst
  have u:=zero_lt_one.trans_le (flux_one hm w (sub_nonneg.mpr ht))
  have h:=separation hm v (hs.trans hst)
  have k:=separation hm w (sub_nonneg.mpr ht)
  rw [←constant_w m T v t]
  exact (mul_le_mul_of_nonneg_right e u.le).trans (cone_product h.le k.le)

theorem incoming_cap (hm : 0<m) (v : Continuous V) (hs : 0≤s) (ht : s≤T) :
    ‖y m V s‖^2≤expense m V T*flux m V s :=
  (y_budget hm v hs).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right (accum_mono v ht) (by positivity)))
    (zero_le_one.trans (flux_one hm v hs)))

theorem outgoing_cap (hm : 0<m) (v : Continuous V) (hs : 0≤s) (ht : s≤T) :
    ‖b m T V s‖^2≤expense m V T*flux m (turn T V) (T-s) := by
  have h := incoming_cap hm (turn_ct T v) (sub_nonneg.mpr ht) (sub_le_self T hs)
  rw [expense,cost_turn] at h
  exact h

theorem entry_limit (hm : 0<m) (v : Continuous V) (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    ‖y m V s‖ * ‖b m T V t‖ / ‖y m V T‖ ≤ expense m V T := by
  have hT := (hs.trans hst).trans ht
  have p := expense_pos hm V hT
  have h := incoming_cap hm v hs (hst.trans ht)
  have k := outgoing_cap hm v (hs.trans hst) ht
  rw [div_le_iff₀ (norm_pos_iff.mpr (W_ne hm v hT))]
  have a : (‖y m V s‖ * ‖b m T V t‖)^2 ≤ (expense m V T * ‖y m V T‖)^2 := by
    rw [mul_pow,mul_pow]
    refine (mul_le_mul h k (sq_nonneg _) ((sq_nonneg _).trans h)).trans ?_
    rw [mul_mul_mul_comm,←sq]
    exact mul_le_mul_of_nonneg_left (separate_flux hm v hs hst ht) (sq_nonneg _)
  exact le_of_sq_le_sq a (by positivity)

end Flow

end UV.OpticalMoment

end

/-! The two one-sided Green values implement the onsite reference, with the upper slot propagated from the left and the lower slot from the right. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable (m T : ℝ) (V : ℝ→ℂ)

def incoming (i : Bool) (s : ℝ) := if i then y m V s else x m V s
def outgoing (i : Bool) (s : ℝ) := if i then -a m T V s else b m T V s
def incomingDual (j : Bool) (s : ℝ) := if j then -x m V s else y m V s
def outgoingDual (j : Bool) (s : ℝ) := if j then b m T V s else a m T V s

def past (i j : Bool) (t s : ℝ) := -incoming m V i t * outgoingDual m T V j s / y m V T
def future (i j : Bool) (t s : ℝ) := outgoing m T V i t * incomingDual m V j s / y m V T

def green (i j : Bool) (t s : ℝ) :=
  if s≤t then future m T V i j t s else past m T V i j t s

variable {m T V} {s t : ℝ}

theorem jump (hm : 0<m) (v : Continuous V) (hT : 0≤T) (i j : Bool) (t : ℝ) :
    future m T V i j t t - past m T V i j t t = if i=j then 1 else 0 := by
  unfold future past
  rw [←sub_div,div_eq_iff (W_ne hm v hT)]
  have w := constant_w m T v t
  unfold wronskian at w
  cases i <;> cases j <;>
    simp [outgoing,incoming,outgoingDual,incomingDual,←w] <;> ring

theorem boundary (m T : ℝ) (v : Continuous V) (j : Bool) (s : ℝ) :
    past m T V false j 0 s=0 ∧ future m T V true j T s=0 := by
  simp [past,future,incoming,outgoing,a,x_zero _ v,x_zero _ (turn_ct T v)]

theorem point_bound (hm : 0<m) (v : Continuous V) (hs : s∈Icc (0:ℝ) T)
    (ht : t∈Icc (0:ℝ) T) (i j : Bool) :
    ‖green m T V i j t s‖≤expense m V T := by
  have in1 (z : ℝ) (p : 0≤z) : ‖incoming m V i z‖≤‖y m V z‖ := by
    cases i
    · exact (separation hm v p).le
    · exact le_rfl
  have in2 (z : ℝ) (p : 0≤z) : ‖incomingDual m V j z‖≤‖y m V z‖ := by
    cases j
    · exact le_rfl
    · simpa [incomingDual] using (separation hm v p).le
  have out1 (z : ℝ) (p : z≤T) : ‖outgoing m T V i z‖≤‖b m T V z‖ := by
    cases i
    · exact le_rfl
    · simpa [outgoing,a,b] using (separation hm (turn_ct T v) (sub_nonneg.mpr p)).le
  have out2 (z : ℝ) (p : z≤T) : ‖outgoingDual m T V j z‖≤‖b m T V z‖ := by
    cases j
    · exact (separation hm (turn_ct T v) (sub_nonneg.mpr p)).le
    · exact le_rfl
  unfold green
  split
  next h =>
    rw [future,norm_div,norm_mul,mul_comm]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (in2 _ hs.1) (out1 _ ht.2) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)).trans (entry_limit hm v hs.1 h ht.2)
  next h =>
    rw [past,norm_div,norm_mul,norm_neg]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (in1 _ ht.1) (out2 _ hs.2) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)).trans (entry_limit hm v ht.1 (le_of_not_ge h) hs.2)

end Flow

end UV.OpticalMoment

end

/-! The two columns away from the jump solve the same pointwise carrier equation. Integrate the one-sided onsite evolution before any absolute estimates. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m T : ℝ}

def link (V : ℝ→ℂ) (i : Bool) (s : ℝ) := if i then conj (V s) else V s
def rate (m : ℝ) (i : Bool) := if i then m else -m

theorem d_in (m : ℝ) (v : Continuous V) (i : Bool) (t : ℝ) :
    HasDerivAt (incoming m V i)
      ((rate m i:ℂ)*incoming m V i t+link V i t*incoming m V (!i) t) t := by
  cases i
  · simpa [incoming,rate,link] using dx m v t
  · simpa [incoming,rate,link,add_comm] using dy m v t

theorem d_out (m T : ℝ) (v : Continuous V) (i : Bool) (t : ℝ) :
    HasDerivAt (outgoing m T V i)
      ((rate m i:ℂ)*outgoing m T V i t+link V i t*outgoing m T V (!i) t) t := by
  cases i
  · convert db m T v t using 1
    simp [rate,outgoing,link]
    ring
  · convert (da m T v t).neg using 1
    simp [rate,outgoing,link]
    ring

theorem past_d (m T : ℝ) (v : Continuous V) (i j : Bool) (s t : ℝ) :
    HasDerivAt (fun u=>past m T V i j u s)
      ((rate m i:ℂ)*past m T V i j t s+link V i t*past m T V (!i) j t s) t := by
  convert (((d_in m v i t).neg.mul_const (outgoingDual m T V j s)).div_const (y m V T)) using 1
  unfold past
  ring

theorem future_d (m T : ℝ) (v : Continuous V) (i j : Bool) (s t : ℝ) :
    HasDerivAt (fun u=>future m T V i j u s)
      ((rate m i:ℂ)*future m T V i j t s+link V i t*future m T V (!i) j t s) t := by
  convert ((d_out m T v i t).mul_const (incomingDual m V j s)).div_const (y m V T) using 1
  unfold future
  ring

theorem link_ct (v : Continuous V) (i : Bool) : Continuous (link V i) := by
  cases i
  · exact v
  · exact continuous_star.comp v

def decay (r s t : ℝ) : ℂ := exp (r*(s-t))

theorem decay_d (r s t : ℝ) :
    HasDerivAt (decay r s) (-(r:ℂ)*decay r s t) t := by
  convert ((((hasDerivAt_id' t).const_sub s).const_mul r).exp).ofReal_comp using 1
  simp [decay,mul_comm]

theorem incoming_step {F G : ℝ→ℂ} (r u v s : ℝ)
    (hf : ∀ t,HasDerivAt F ((r:ℂ)*F t+G t) t) (hg : Continuous G) :
    (∫ t in u..v,decay r s t*G t)=decay r s v*F v-decay r s u*F u := by
  have d (t : ℝ) : HasDerivAt (fun t=>decay r s t*F t) (decay r s t*G t) t := by
    convert (decay_d r s t).mul (hf t) using 1
    ring
  have c : Continuous (decay r s) := continuous_iff_continuousAt.mpr fun t=>(decay_d r s t).continuousAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>d t)
    ((c.mul hg).intervalIntegrable _ _)

theorem decay_same (r s : ℝ) : decay r s s=1 := by simp [decay]

end Flow

end UV.OpticalMoment

end

/-! No single marked off-diagonal hop needs an L¹ bound on a lone resolvent. Its trace has exactly one more hop in an ordered half of the slab. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m T : ℝ}

theorem past_ct (m T : ℝ) (v : Continuous V) (i j : Bool) (s : ℝ) :
    Continuous (fun t=>past m T V i j t s) :=
  continuous_iff_continuousAt.mpr fun t=>(past_d m T v i j s t).continuousAt

theorem future_ct (m T : ℝ) (v : Continuous V) (i j : Bool) (s : ℝ) :
    Continuous (fun t=>future m T V i j t s) :=
  continuous_iff_continuousAt.mpr fun t=>(future_d m T v i j s t).continuousAt

theorem extra_upper (hm : 0<m) (v : Continuous V) (hT : 0≤T) (s : ℝ) :
    green m T V false true s s =
      ∫ t in (0:ℝ)..s,decay (-m) s t * (V t * past m T V true true t s) := by
  have a:=incoming_step (F:=fun t=>past m T V false true t s) (G:=fun t=>V t*past m T V true true t s)
    (-m) 0 s s (past_d m T v false true s) (v.mul (past_ct m T v true true s))
  dsimp only at a
  rw [a,decay_same,one_mul,(boundary m T v true s).1,mul_zero,sub_zero,green,if_pos le_rfl]
  exact sub_eq_zero.mp ((jump hm v hT false true s).trans (if_neg Bool.false_ne_true))

theorem extra_lower (m T : ℝ) (v : Continuous V) (s : ℝ) :
    green m T V true false s s =
      -(∫ t in s..T,decay m s t * (conj (V t) * future m T V false false t s)) := by
  have a:=incoming_step (F:=fun t=>future m T V true false t s)
    (G:=fun t=>conj (V t)*future m T V false false t s) m s T s (future_d m T v true false s)
    ((link_ct v true).mul (future_ct m T v false false s))
  dsimp only at a
  rw [a,decay_same,one_mul,(boundary m T v false s).2,mul_zero,zero_sub,neg_neg,green,if_pos le_rfl]

theorem past_bound (hm : 0<m) (v : Continuous V) {s t : ℝ} (ht : 0≤t) (h : t≤s) (hs : s≤T)
    (i j : Bool) : ‖past m T V i j t s‖≤expense m V T := by
  have p : ‖incoming m V i t‖≤‖y m V t‖ := by
    cases i
    · exact (separation hm v ht).le
    · exact le_rfl
  have q : ‖outgoingDual m T V j s‖≤‖b m T V s‖ := by
    cases j
    · exact (separation hm (turn_ct T v) (sub_nonneg.mpr hs)).le
    · exact le_rfl
  rw [past,norm_div,norm_mul,norm_neg]
  exact (div_le_div_of_nonneg_right (mul_le_mul p q (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _)).trans (entry_limit hm v ht h hs)

theorem future_bound (hm : 0<m) (v : Continuous V) {s t : ℝ} (hs : 0≤s) (h : s≤t) (ht : t≤T)
    (i j : Bool) : ‖future m T V i j t s‖≤expense m V T := by
  have p:= point_bound hm v ⟨hs,h.trans ht⟩ ⟨hs.trans h,ht⟩ i j
  rwa [green,if_pos h] at p

end Flow

end UV.OpticalMoment

end

