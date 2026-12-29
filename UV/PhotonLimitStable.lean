import UV.PhotonLimitTemper

/-! Countably many tests suffice for simultaneous identities on samples. The relevant topology uses compact convergence and one real seminorm bound. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Tempered
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ:Measure E}

abbrev Trace (E:Type) [TopologicalSpace E]:=C(E,ℝ)×ℝ
def note (μ:Measure E) (f:SchwartzMap E ℝ):Trace E:=(⟨_,f.continuous⟩,control μ f)

def Stable (μ:Measure E) (z:SchwartzMap E ℝ→L[ℝ] ℝ):Prop:=
  ∀ u:ℕ→SchwartzMap E ℝ,∀ f,Tendsto (fun n=>note μ (u n)) atTop (𝓝 (note μ f))→
    Tendsto (fun n=>z (u n)) atTop (𝓝 (z f))

theorem stable_zero (μ:Measure E):Stable μ 0:=by
  intro u f h
  exact tendsto_const_nhds

variable [BorelSpace E]
theorem stable_distribution {g:E→ℝ} (a:Measurable g) (i:Integrable (fun x=>tail μ x*g x) μ):
    Stable μ (asDistribution a i):=by
  intro u f h
  change Tendsto (fun n=>∫ x,u n x*g x ∂μ) atTop (𝓝 (∫ x,f x*g x ∂μ))
  apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖tail μ x*g x‖*(control μ f+1))
  · exact Eventually.of_forall fun n=>(smear_int a i (u n)).aestronglyMeasurable
  · filter_upwards [h.snd_nhds.eventually (gt_mem_nhds (lt_add_one (control μ f)))] with n b
    filter_upwards with x
    exact (weighted_bound (μ:=μ) (u n) g x).trans
      (mul_le_mul_of_nonneg_left (le_of_lt b) (norm_nonneg _))
  · exact i.norm.mul_const _
  filter_upwards with x
  have s:=((continuous_eval_const x).tendsto (note μ f).1).comp h.fst_nhds
  exact s.mul_const _

end Tempered
end UV.PhotonLimit
