import UV.ParityAnalyticIntegrate

/-! An exact real-variable expression for the Poisson integral of
each slice. It depends continuously on a pointwise limit of the
primitives under the single common Lipschitz bound. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped NNReal
def increment (A : ℝ → ℝ) (x y t : ℝ) := (A (x+y*t)-A x)/y

theorem increment_cont {A : ℝ → ℝ} (ha : Continuous A) (x y : ℝ) :
    Continuous (increment A x y) := by unfold increment;fun_prop

variable {C : ℝ≥0} {A : ℝ → ℝ} {y : ℝ}

theorem increment_bound (ha : LipschitzWith C A) (x : ℝ) (hy : 0<y) (t : ℝ) :
    |increment A x y t| ≤ (C:ℝ)*|t| := by
  have h := ha.dist_le_mul (x+y*t) x
  rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos hy] at h
  rw [increment,abs_div,abs_of_pos hy]
  exact (div_le_iff₀ hy).mpr (h.trans_eq (by ring))

theorem increment_deriv {g : ℝ → ℝ} (h : Continuous g) (x : ℝ) (hy : 0<y) (t : ℝ) :
    HasDerivAt (increment (primitive g) x y) (g (x+y*t)) t := by
  have hf : HasDerivAt (fun u => x+y*u) y t := by
    simpa using ((hasDerivAt_id' t).const_mul y).const_add x
  have he := (((primitive_deriv h (x+y*t)).comp t hf).sub_const (primitive g x)).div_const y
  rw [mul_div_cancel_right₀ _ hy.ne'] at he
  exact he

theorem slice_kernel {g : ℝ → ℝ} (h : Continuous g) (hb : ∀ t,|g t|≤(C:ℝ))
    (x : ℝ) (hy : 0<y) :
    (∫ t,cauchy t * g (x+y*t))= -(∫ t,rate t*increment (primitive g) x y t) :=
  primitive_kernel C.coe_nonneg (h.comp (continuous_const.add (continuous_const.mul continuous_id)))
    (fun _ => hb _) (increment_bound (primitive_lip h hb) x hy) (increment_deriv h x hy)

theorem kernel_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {G : ι → ℝ → ℝ} {g : ℝ → ℝ} (hb : ∀ᶠ j in l,∀ t,|G j t|≤(C:ℝ)*|t|)
    (hc : ∀ᶠ j in l,Continuous (G j)) (hl : ∀ t,Tendsto (fun j => G j t) l (𝓝 (g t))) :
    Tendsto (fun j => ∫ t,rate t*G j t) l (𝓝 (∫ t,rate t*g t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => cauchy t*(2*C))
    ?_ ?_ (cauchy_int.mul_const _) ?_
  · exact hc.mono fun _ h => (rate_cont.mul h).aestronglyMeasurable
  · exact hb.mono fun _ h => .of_forall fun t => rate_bound C.coe_nonneg (h t)
  exact .of_forall fun t => tendsto_const_nhds.mul (hl t)

variable {F : ℂ → ℂ}

theorem primitive_average (hf : UpperAnalytic F) (hb : InStrip F C)
    {φ : ℕ → ℕ} (hp : StrictMono φ)
    (ha : ∀ x,Tendsto (fun j => primitive (fun v => AtHeight F v (height (φ j))) x)
      atTop (𝓝 (A x))) (x : ℝ) (hy : 0<y) :
    (∫ t,rate t * increment A x y t)= -(Real.pi * AtHeight F x y) := by
  let a := fun j => height (φ j)
  let P := fun j => primitive (fun v => AtHeight F v (a j))
  have hc (j) : Continuous (fun v => AtHeight F v (a j)) := horizontal_cont hf (height_pos _)
  have hd (j) := horizontal_bound hb (height_pos (φ j))
  have hz (j) : LipschitzWith C (P j) := primitive_lip (hc j) (hd j)
  have h1 : Tendsto (fun j => ∫ t,rate t*increment (P j) x y t) atTop
      (𝓝 (∫ t,rate t*increment A x y t)) :=
    kernel_limit (C:=C) (.of_forall fun j => increment_bound (hz j) x hy)
      (.of_forall fun j => increment_cont (hz j).continuous x y)
      (fun t => ((ha (x+y*t)).sub (ha x)).div_const y)
  have ha' : Tendsto a atTop (𝓝 0) := (height_zero.mono_right nhdsWithin_le_nhds).comp hp.tendsto_atTop
  have ht : Tendsto (fun j => AtHeight F x (y+a j)) atTop (𝓝 (AtHeight F x y)) := by
    have he : ContinuousAt (AtHeight F x) y := by
      apply Complex.continuous_im.continuousAt.comp
      apply (hf ((x:ℂ)+(y:ℂ)*I) (by simpa using hy)).continuousAt.comp (f:=fun v : ℝ => (x:ℂ)+v*I)
      fun_prop
    have ht' : Tendsto (fun j => y+a j) atTop (𝓝 y) := by simpa using ha'.const_add y
    exact he.tendsto.comp ht'
  refine tendsto_nhds_unique h1 ((ht.const_mul Real.pi).neg.congr' ?_)
  filter_upwards with j
  have h := line_poisson hf hb x hy (height_pos (φ j))
  rw [slice_kernel (hc j) (hd j) x hy] at h
  exact (neg_eq_iff_eq_neg.mpr h.symm)

end UV.ParityFinish
