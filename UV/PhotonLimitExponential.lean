import UV.PhotonLimitSingleSource
import UV.CompletionNonnegativeFatou

/-! Integrability and the sharp one-sided moment generating function bound follow by removing the cap. Each capped estimate is stable under moving tests. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}

def ExpBound (D:Law) (x:D.H) (t B:ℝ):Prop:=
  Integrable (fun a=>exp (t*x a)) D.μ ∧ (∫ a,exp (t*x a) ∂D.μ)≤B

theorem uncap {D:Law} {v:D.H} {t b:ℝ} (p:0≤b)
    (h:∀ k, (∫ a,capped t k (v a) ∂D.μ)≤b):ExpBound D v t b:=by
  refine NonnegativeFatou.integrable_limit_of_bounded_integrals
    (u:=fun k a=>capped t k (v a)) p
    (fun k=>Integrable.of_bound ((capped_cont t k).comp_aestronglyMeasurable (Lp.memLp v).1) _
      (ae_of_all _ fun _=>capped_le ..))
    (fun k=>ae_of_all _ fun _=>capped_nn ..) h
    ((show Continuous (fun y=>exp (t*y)) by fun_prop).comp_aestronglyMeasurable (Lp.memLp v).1)
    (ae_of_all _ fun _=>(exp_pos _).le) ?_
  filter_upwards with a
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp (t*v a)))] with n l
  exact (min_eq_right l).symm

variable [IsProbabilityMeasure μ]
  {ι:Type} {l:Filter ι} [l.NeBot] [l.IsCountablyGenerated]
  {W:ι→Ω→ℝ} {w:Ω→ℝ} {K:ℝ}
  (m:∀ i,AEStronglyMeasurable (W i) μ) (h:∀ i,∀ᵐ a ∂μ,‖W i a‖≤K)
  (t:∀ᵐ a ∂μ,Tendsto (fun i=>W i a) l (𝓝 (w a)))
include m h t

theorem cap_limit (A:Weight μ) (a:w=A.f) {u:ι→Lp ℝ 2 μ} {x:Lp ℝ 2 μ}
    {b:ι→ℝ} {B:ℝ} (g:Tendsto u l (𝓝 x)) (y:Tendsto b l (𝓝 B))

    {f:ℝ→ℝ} (c:Continuous f) {k:ℝ} (bk:∀ a,‖f a‖≤k)
    (v:∀ i,(∫ a,f (u i a)*W i a ∂μ)≤b i*(∫ a,W i a ∂μ)):
    (∫ a,f (A.test x a) ∂A.law.μ)≤B:=by
  subst w
  have g₁:=mass_limit m h t
  obtain ⟨r,s,o⟩:=(tendstoInMeasure_of_tendsto_Lp g).exists_seq_tendsto_ae'
  have l₃:Tendsto (fun n=>∫ a,f (u (r n) a)*W (r n) a ∂μ) atTop
      (𝓝 (∫ a,f (x a)*A.f a ∂μ)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>k*K)
      (fun i=>(c.comp_aestronglyMeasurable (Lp.memLp _).1).mul (m _)) _ _ _
    · exact integrable_const _
    · exact fun n=>(h (r n)).mono fun a ha=>
        (norm_mul ..).le.trans (mul_le_mul (bk _) ha (norm_nonneg _)
          ((norm_nonneg _).trans (bk 0)))
    filter_upwards [o,t] with i p q
    exact ((c.tendsto _).comp p).mul (q.comp s)
  have f₁: (∫ a,f (A.test x a) ∂A.law.μ)=(∫ a,f (x a)*A.f a ∂μ)/A.mass:=
    (integral_congr_ae ((A.test_ae x).mono fun _ d=>congrArg f d)).trans (A.integral _)
  rw [f₁,div_le_iff₀ A.large]
  exact le_of_tendsto_of_tendsto l₃ ((y.mul g₁).comp s)
    (.of_forall fun i=>v (r i))


end UV.PhotonLimit
