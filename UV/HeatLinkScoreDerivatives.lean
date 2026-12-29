import UV.HeatLinkVariationSmooth

/-! Pass to a derivative through pointwise convergence using a uniform next derivative bound. Applying the argument repeatedly avoids any interchange assumption. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton


theorem derivative_limit {I : Type} {l : Filter I} [l.NeBot]
    {F : I → ℝ → ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hd : ∀ i, Differentiable ℝ (F i)) (hd₂ : ∀ i, Differentiable ℝ (deriv (F i)))
    (hf : Differentiable ℝ f)
    (h : ∀ᶠ i in l, ∀ x, ‖deriv (deriv (F i)) x‖ ≤ C)
    (p : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) (x : ℝ) :
    Tendsto (fun i => deriv (F i) x) l (𝓝 (deriv f x)) := by
  have hc : 0 ≤ C := by
    obtain ⟨_,q⟩ := h.exists
    exact (norm_nonneg _).trans (q x)
  rw [Metric.tendsto_nhds]
  intro ε he
  have ep : 0 < ε/3 := by positivity
  have s : Tendsto (fun y => (f y - f x)/(y-x)) (𝓝[>] x) (𝓝 (deriv f x)) := by
    exact ((hasDerivAt_iff_tendsto_slope.mp (hf x).hasDerivAt).mono_left (nhdsGT_le_nhdsNE x)).congr
      (fun y => slope_def_field f x y)
  have u : Tendsto (fun y => C * (y - x)) (𝓝[>] x) (𝓝 0) := by
    simpa using ((show Tendsto (fun y => y) (𝓝[>] x) (𝓝 x)
      from nhdsWithin_le_nhds).sub_const x).const_mul C
  have above : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
  obtain ⟨y,hy,hs,hc'⟩ := (above.and ((s.eventually
    (Metric.ball_mem_nhds _ ep)).and (u.eventually (gt_mem_nhds ep)))).exists
  have lt : x < y := hy
  have q := ((p y).sub (p x)).div_const (y-x)
  filter_upwards [h,q.eventually (Metric.ball_mem_nhds _ ep)] with i hi hw
  obtain ⟨z,hz,g⟩ := exists_hasDerivAt_eq_slope (F i) (deriv (F i)) lt
    (hd i).continuous.continuousOn (fun z _ => (hd i z).hasDerivAt)
  have b := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun w _ => hd₂ i w) (fun w _ => hi w) (mem_univ x) (mem_univ z)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hz.1),g] at b
  have v : dist (deriv (F i) x) ((F i y-F i x)/(y-x)) < ε/3 := by
    rw [dist_comm,Real.dist_eq]
    exact b.trans_lt ((mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2.le _) hc).trans_lt hc')
  have a := dist_triangle (deriv (F i) x) ((F i y-F i x)/(y-x)) (deriv f x)
  have t := dist_triangle ((F i y-F i x)/(y-x)) ((f y-f x)/(y-x)) (deriv f x)
  linarith only [a,t,v,Metric.mem_ball.mp hs,Metric.mem_ball.mp hw]

theorem all_derivatives {I : Type} {l : Filter I} [l.NeBot]
    {F : I → ℝ → ℝ} {f : ℝ → ℝ} (hd : ∀ i, ContDiff ℝ ∞ (F i))
    (hf : ContDiff ℝ ∞ f)
    (h : ∀ n, ∃ C, ∀ᶠ i in l, ∀ x, ‖iteratedDeriv n (F i) x‖ ≤ C)
    (p : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) (n : ℕ) (x : ℝ) :
    Tendsto (fun i => iteratedDeriv n (F i) x) l (𝓝 (iteratedDeriv n f x)) := by
  have d {g : ℝ → ℝ} (s : ContDiff ℝ ∞ g) (j : ℕ) : Differentiable ℝ (iteratedDeriv j g) :=
    s.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top _))
  induction n generalizing x with
  | zero => simpa using p x
  | succ n ih =>
    obtain ⟨C,b⟩ := h (n+1+1)
    simp only [iteratedDeriv_succ] at b ⊢
    apply derivative_limit (fun i => d (hd i) n) _ (d hf n) b ih
    exact fun i => by rw [←iteratedDeriv_succ];exact d (hd i) (n+1)


end UV.HeatBulk.Score
