import UV.PhotonLimitPowers

/-! A single positive representing measure works at every real nonnegative time. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral
variable {F:ℝ→ℝ} {a:ℝ} (h:Hankel F) (p:0≤a)

include h
theorem all_times (b:0<F 0) (c:Continuous F):
    ∃ μ:Measure UnitRay,IsFiniteMeasure μ ∧ μ.real univ=F 0 ∧
      ∀ t:ℝ,0≤t→profile μ t=F t:=by
  choose μ l m r using fit h b
  obtain ⟨s,v,ν,u,d,q⟩:=on_ray μ (F 0) b m
  refine ⟨ν,u,d,fun t a=>?_⟩
  have e (n:ℕ):(0:ℝ)≤(slot t n:ℝ)*gap n:=mul_nonneg (Nat.cast_nonneg _) (gap_pos _).le
  have w:Tendsto (fun n=>profile (μ n) t) atTop (𝓝 (F t)):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((c.tendsto t).comp (bracket a).2) ((c.tendsto t).comp (bracket a).1) ?_ ?_
    · intro n
      simp only [Function.comp_apply,←r n]
      exact decay _ a (hi t n)
    intro n
    simp only [Function.comp_apply,←r n]
    exact decay _ (e n) (lo a n)
  exact tendsto_nhds_unique (q (powers t a)) (w.comp v.tendsto_atTop)

end Spectral
end UV.PhotonLimit
