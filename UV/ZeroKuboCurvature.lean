import UV.ZeroKuboMoments
import Mathlib.Analysis.Calculus.Deriv.Slope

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
