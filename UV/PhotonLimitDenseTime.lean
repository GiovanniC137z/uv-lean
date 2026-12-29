import UV.PhotonLimitBlend

/-! An eventually uniform modulus and rational-time limits suffice for pointwise convergence at every time and continuity of the limiting kernel. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace ConvexLimit


theorem dense_time (f:ℕ→ℝ→ℝ) (C:ℝ)
    (h:∀ t s,∀ᶠ n in atTop,dist (f n t) (f n s)≤C*√|t-s|)
    (d:∀ t:ℚ,∃ z,Tendsto (fun n=>f n t) atTop (𝓝 z)):
    ∃ g:ℝ→ℝ,Continuous g ∧ ∀ t,Tendsto (fun n=>f n t) atTop (𝓝 (g t)):=by
  have a (x ε:ℝ) (p:0<ε):∃ y:ℚ,C*√|x-y|<ε:=by
    have u:Continuous (fun t:ℝ=>C*√|x-t|):=by fun_prop
    obtain ⟨r,b,w⟩:=Metric.continuousAt_iff.mp (u.continuousAt (x:=x)) ε p
    obtain ⟨y,q⟩:=Metric.denseRange_iff.mp (Rat.denseRange_cast (𝕜:=ℝ)) x r b
    have t:=w (show dist (y:ℝ) x<r by rw [dist_comm];exact q)
    simp only [sub_self,abs_zero,sqrt_zero,mul_zero,dist_zero_right,Real.norm_eq_abs] at t
    exact ⟨y,(le_abs_self _).trans_lt t⟩
  have v (t:ℝ):CauchySeq (fun n=>f n t):=by
    refine Metric.cauchySeq_iff.mpr fun ε p=>?_
    obtain ⟨y,q⟩:=a t (ε/3) (by linarith)
    obtain ⟨z,l⟩:=d y
    obtain ⟨N,b⟩:=eventually_atTop.mp ((h t y).and (Metric.tendsto_nhds.mp l (ε/6) (by linarith)))
    refine ⟨N,fun i u j w=>?_⟩
    have k:dist (f i t) z<ε/2:=by linarith [(b i u).1,(b i u).2,dist_triangle (f i t) (f i y) z]
    have r:dist (f j t) z<ε/2:=by linarith [(b j w).1,(b j w).2,dist_triangle (f j t) (f j y) z]
    linarith [dist_triangle_right (f i t) (f j t) z]
  choose g l using fun t=>cauchySeq_tendsto_of_complete (v t)
  refine ⟨g,continuous_iff_continuousAt.mpr fun t=>?_,l⟩
  have z:Continuous (fun s:ℝ=>C*√|s-t|):=by fun_prop
  have m:=z.tendsto t
  simp only [sub_self,abs_zero,sqrt_zero,mul_zero] at m
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _=>dist_nonneg) (fun s=>le_of_tendsto ((l s).dist (l t)) (h s t)) m

end ConvexLimit
end UV.PhotonLimit
