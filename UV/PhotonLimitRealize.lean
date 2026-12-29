import UV.PhotonLimitStable
import UV.PhotonLimitRandomBound
import UV.PhotonLimitSeminorm

/-! Actual tempered samples, with a single exceptional set for the continuity bound. Cylinder observables have the same values as the corresponding mean-square integrals. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Law
variable (D:Law)
open Tempered
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ:Measure E) [SFinite μ] [μ.HasTemperateGrowth]
    (X:E→D.H) (c:Continuous X) (b:∃ M,∀ x,‖X x‖≤M)


include c b
omit [SFinite μ] [μ.HasTemperateGrowth] [NormedSpace ℝ E] in
theorem weight_good {f:E→ℝ} (a:Continuous f) (i:Integrable f μ):Integrable (fun x=>f x • X x) μ:=by
  obtain ⟨M,m⟩:=b
  refine (i.norm.mul_const M).mono' (a.smul c).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (m x) (norm_nonneg _)

theorem tempered:
    ∃ z:D.Ω→(SchwartzMap E ℝ→L[ℝ] ℝ),(∀ ω,Stable μ (z ω)) ∧
    (∀ M,(∀ x,‖X x‖≤M)→∃ s:D.Ω→ℝ,Integrable s D.μ ∧ (∀ ω,0≤s ω) ∧
      (∫ ω,s ω ∂D.μ)≤(∫ x,‖tail μ x‖ ∂μ)*M ∧ ∀ ω f,|z ω f|≤s ω*control μ f) ∧ ∀ f,
      Measurable (fun ω=>z ω f) ∧
      (fun ω=>z ω f)=ᵐ[D.μ] ⇑(∫ x,f x • X x ∂μ):=by
  classical
  obtain ⟨r⟩:=D.version X c
  have a (ω:D.Ω):Measurable (fun x=>r.value x ω):=
    r.joint.comp (measurable_id.prodMk measurable_const)
  let ok (ω:D.Ω):=Integrable (fun x=>tail μ x*r.value x ω) μ
  have h:MeasurableSet {ω|ok ω}:=
    measurableSet_integrable (f:=fun ω x=>tail μ x*r.value x ω)
      (((r.series_m (tail_ct μ).measurable).comp measurable_swap).stronglyMeasurable)
  have j:=r.integrable (tail_ct μ).measurable
      (D.weight_good μ X c b (tail_ct μ) (tail_int μ))
  have t:∀ᵐ ω ∂D.μ,ok ω:=j.prod_left_ae
  let z (ω:D.Ω):SchwartzMap E ℝ→L[ℝ] ℝ:=if w:ok ω then asDistribution (a ω) w else 0
  refine ⟨z,?_,?_,fun f=>?_⟩
  · intro ω
    unfold z
    split
    · exact stable_distribution _ _
    exact stable_zero _
  · intro M m
    have e:=r.expected μ m j
    refine ⟨r.size μ,e.1,r.positive μ,e.2,fun ω f=>?_⟩
    by_cases d:ok ω
    · rw [show z ω=asDistribution (a ω) d from dif_pos d,←Real.norm_eq_abs]
      change ‖∫ x,f x*r.value x ω ∂μ‖≤_
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (smear_int (a ω) d f).norm
        (d.norm.mul_const _) (weighted_bound f _)).trans ?_
      rw [integral_mul_const]
      exact le_rfl
    rw [show z ω=0 from dif_neg d,ContinuousLinearMap.zero_apply,abs_zero]
    exact mul_nonneg (r.positive μ ω) (control_nn μ f)
  have e:(fun ω=>z ω f)=({ω|ok ω}:Set D.Ω).indicator (fun ω=>∫ x,f x*r.value x ω ∂μ):=by
    funext ω
    by_cases u:ok ω
    · rw [indicator_of_mem (show ω∈{i|ok i} from u)];dsimp only [z];rw [dif_pos u];rfl
    rw [indicator_of_notMem (show ω∉{i|ok i} from u)];dsimp only [z];rw [dif_neg u];rfl
  rw [e]
  constructor
  · exact ((r.series_m f.continuous.measurable).stronglyMeasurable.integral_prod_left'
      (μ:=μ)).measurable.indicator h
  refine EventuallyEq.trans ?_ (r.commutes f.continuous.measurable (D.weight_good μ X c b f.continuous f.integrable))
  filter_upwards [t] with ω u
  exact indicator_of_mem (show ω∈{i|ok i} from u) _

end Law
end UV.PhotonLimit
