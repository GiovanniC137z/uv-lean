import UV.RadialLipschitzMass

/-! A bounded almost-everywhere limit acts strongly on every fixed L² field, including the derivative-density term in a radial multiplier identity. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.Decay.Localization

set_option maxHeartbeats 1300000

open Band
open scoped NNReal

variable {S:Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {A:ℝ} {f:ℕ→ℝ→ℝ} (b:∀ j,Bound (f j) A) {w:ℝ→ℝ} (u:Chart.Space S)

theorem bound_limit (t:∀ᵐ r ∂dr,Tendsto (fun j=>f j r) atTop (𝓝 (w r)))
    (b:∀ j,Bound (f j) A):Bound w A:=by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun i=>(b i).m) t,?_⟩
  filter_upwards [t,ae_all_iff.mpr (fun j=>(b j).le)] with r l e
  exact le_of_tendsto l.abs (.of_forall e)

theorem act_sub {g k:ℝ→ℝ} {B C:ℝ} (a:Bound g B) (d:Bound k C):
    ‖a.act u-d.act u‖^2=mass (fun r=>g r-k r) u:=by
  rw [norm_sq,mass]
  refine integral_congr_ae ?_
  filter_upwards [a.rep u,d.rep u,Lp.coeFn_sub (a.act u) (d.act u)] with r h e z
  rw [z,Pi.sub_apply,h,e,←sub_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem strong {v:Bound w A} (t:∀ᵐ r ∂dr,Tendsto (fun j=>f j r) atTop (𝓝 (w r))):
    Tendsto (fun j=>(b j).act u) atTop (𝓝 (v.act u)):=by
  have z:Tendsto (fun j=>mass (fun r=>f j r-w r) u) atTop (𝓝 (∫ _r:ℝ,(0:ℝ) ∂dr)):=by
    refine tendsto_integral_filter_of_dominated_convergence (fun r=>(A+A)^2*‖u r‖^2)
      (.of_forall ?_) (.of_forall ?_) ((norm_int u).const_mul _) ?_
    · intro j
      exact (((b j).m.sub v.m).pow 2).mul ((Lp.aestronglyMeasurable u).norm.pow 2)
    · intro j
      filter_upwards [(b j).le,v.le] with r h e
      rw [Real.norm_of_nonneg (by positivity : 0≤(f j r-w r)^2*‖u r‖^2)]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (((abs_sub ..).trans (add_le_add h e)).trans (le_abs_self _))) (sq_nonneg _)
    filter_upwards [t] with r h
    simpa using ((h.sub_const (w r)).pow 2).mul_const (‖u r‖^2)
  rw [integral_zero] at z
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp_rw [←fun j=>act_sub u (b j) v] at z
  simpa only [dist_eq_norm,sqrt_sq (norm_nonneg _),sqrt_zero] using z.sqrt


end UV.WilsonForm.Decay.Localization
