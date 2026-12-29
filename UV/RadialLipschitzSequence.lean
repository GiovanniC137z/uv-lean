import UV.RadialLipschitzAverage

/-! Uniformly bounded smooth multipliers with the correct almost-everywhere derivative. Only the extension to the real line uses values outside the open radial interval. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.Decay.Localization

set_option maxHeartbeats 1300000

open Band
open scoped NNReal

def step (n:ℕ):ℝ:=1/(n+1:ℝ)
theorem positive (n:ℕ):0<step n:=by unfold step;positivity
theorem small (n:ℕ):step n≤1:=by
  rw [step,div_le_iff₀ (by positivity)]
  simp

theorem vanishes:Tendsto step atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat

structure Sequence (w:ℝ→ℝ) where
  W:ℕ→Weight
  B:ℝ
  uniform:∀ i,(W i).D=B
  value:∀ r∈interval,Tendsto (fun i=>(W i).w r) atTop (𝓝 (w r))
  derivs:∀ᵐ r ∂dr,Tendsto (fun i=>deriv (W i).w r) atTop (𝓝 (deriv w r))

variable {f w:ℝ→ℝ} {K:ℝ≥0} (a:LipschitzWith K f)
    {g:ℕ→ℝ→ℝ} (c:∀ n,ContDiff ℝ ∞ (g n)) (b:∀ n x,dist (g n x) (f x)<step n^2)

include a c b in
theorem estimate (n:ℕ) :
    let B:=|f 0|+2*(K:ℝ)+2
    (∀ x∈interval,|average (g n) (step n) x|≤B) ∧
    (∀ x∈interval,|deriv (average (g n) (step n)) x|≤B):=by
  intro B
  have u:=positive n
  have d:=small n
  have p:=(K.coe_nonneg)
  constructor
  · intro x hx
    have h:=a.dist_le_mul x 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero,abs_of_pos hx.1] at h
    have e:=average_close (c n).continuous a u (b n) x
    have j:=abs_sub_abs_le_abs_sub (average (g n) (step n) x) (f x)
    have k:=abs_sub_abs_le_abs_sub (f x) (f 0)
    unfold B
    nlinarith [hx.2]
  · intro x _
    rw [average_deriv (c n).continuous]
    have z:=a.dist_le_mul (x+step n) x
    rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_of_pos u] at z
    have r:|slope f (step n) x|≤K:=by
      rw [slope,abs_div, abs_of_pos u,div_le_iff₀ u]
      exact z
    have s:=slope_close u (b n) x
    have l:=abs_sub_abs_le_abs_sub (slope (g n) (step n) x) (slope f (step n) x)
    unfold B
    linarith [abs_nonneg (f 0)]

include a c b in
theorem values (x:ℝ):Tendsto (fun n=>average (g n) (step n) x) atTop (𝓝 (f x)):=by
  have h:=(vanishes.pow 2).add (vanishes.const_mul (K:ℝ))
  simp only [zero_pow (by decide : 2≠0),mul_zero,zero_add] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _=>dist_nonneg) (fun n=>by rw [Real.dist_eq];exact average_close (c n).continuous a (positive n) (b n) x) h

include c b in
theorem derivatives {x:ℝ} (t:DifferentiableAt ℝ f x):
    Tendsto (fun n=>deriv (average (g n) (step n)) x) atTop (𝓝 (deriv f x)):=by
  have p:Tendsto step atTop (𝓝[≠] 0):=
    tendsto_nhdsWithin_iff.mpr ⟨vanishes,.of_forall fun n=>(positive n).ne'⟩
  have z:Tendsto (fun n=>slope f (step n) x) atTop (𝓝 (deriv f x)):=by
    simpa only [Function.comp_def,smul_eq_mul,slope,div_eq_inv_mul] using t.hasDerivAt.tendsto_slope_zero.comp p
  have h:=vanishes.const_mul 2
  rw [mul_zero] at h
  have m:Tendsto (fun n=>slope (g n) (step n) x-slope f (step n) x) atTop (𝓝 0):=
    squeeze_zero_norm (fun n=>by rw [Real.norm_eq_abs];exact slope_close (positive n) (b n) x) h
  simp_rw [fun n=>average_deriv (c n).continuous]
  simpa only [sub_add_cancel,zero_add] using m.add z


end UV.WilsonForm.Decay.Localization
