import UV.PhotonLimitTrigFinite
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Use the sum of the two push-forward measures to approximate both slots by the same functions. No prior identification of the reflected and unreflected marginal measures is needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Mixed
open UV.OpticalMoment Magnetic
open scoped BoundedContinuousFunction
variable {A:Type} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  {ν:Measure A} {g:A→ℂ} (m:Measurable g)


variable [IsFiniteMeasure ν]
theorem dense [NormalSpace A] [ν.WeaklyRegular] (a:MemLp g 2 ν):
    ∃ u:ℕ→(A→ᵇℂ),Tendsto (fun n=>eLpNorm ((⇑(u n):A→ℂ)-g) 2 ν) atTop (𝓝 0):=by
  have d:=BoundedContinuousFunction.toLp_denseRange ℂ ν ℂ (by norm_num:(2:ℝ≥0∞)≠⊤)
  obtain ⟨z,h,t⟩:=mem_closure_iff_seq_limit.mp (d (a.toLp _))
  choose u p using h
  refine ⟨u,?_⟩
  have e:=(Lp.tendsto_Lp_iff_tendsto_eLpNorm z g a).mp t
  refine e.congr fun n=>eLpNorm_congr_ae ?_
  rw [←p n]
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 ν ℂ (u n)] with x k
  rw [Pi.sub_apply,Pi.sub_apply,k]

variable {D:Law} {x:D.Ω→A} (b:Measurable x)

theorem boundedL2 (a:A→ᵇℂ) (b:Measurable x):MemLp (⇑a ∘ x) 2 D.μ:=
  MemLp.of_bound (a.continuous.measurable.comp b).aestronglyMeasurable ‖a‖
    (ae_of_all _ fun _=>a.norm_coe_le_norm _)

include b m
omit [IsFiniteMeasure ν] in
theorem transfer {u:ℕ→A→ᵇℂ} (j:MemLp (g ∘ x) 2 D.μ) (d:D.μ.map x≤ν)
    (h:Tendsto (fun n=>eLpNorm ((⇑(u n):A→ℂ)-g) 2 ν) atTop (𝓝 0)):
    Tendsto (fun n=>(boundedL2 (u n) b).toLp _) atTop (𝓝 (j.toLp _)):=by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ j]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _=>bot_le) (fun n=>?_ )
  refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure _ d)
  rw [eLpNorm_map_measure (g:=⇑(u n)-g) ((u n).continuous.measurable.sub m).aestronglyMeasurable b.aemeasurable]
  apply eLpNorm_congr_ae
  filter_upwards [(boundedL2 (u n) b).coeFn_toLp] with ω hω
  rw [Pi.sub_apply,hω]
  rfl

end Mixed
end UV.PhotonLimit
