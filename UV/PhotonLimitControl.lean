import UV.PhotonLimitMovingTest

/-! Transfer of bounded fourth-power minorants under simultaneous removal of the projections. Only the exact law needs to be centered. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}


def Controlled (P:Law) (x:P.H) (b:ℝ):Prop:=
  ∀ f:ℝ→ℝ,Continuous f→(∀ z,‖f z‖≤z^4)→(∃ k,∀ z,‖f z‖≤k)→
    (∫ a,f (x a) ∂P.μ)≤b

theorem SmallFour.replace {y z:Ω→ℝ} {w:Ω→ℝ} {b:ℝ} (a:SmallFour μ w y b)
    (h:y=ᵐ[μ] z):SmallFour μ w z b:=by
  have t (f:ℝ→ℝ):(∫ a,f (y a)*w a ∂μ)=(∫ a,f (z a)*w a ∂μ):=
    integral_congr_ae (h.mono fun _ e=>by simp only [e])
  intro p f c i
  rw [←t]
  exact a (by exact (mul_le_mul_of_nonneg_left (le_of_eq (congrArg abs (t (fun a=>a^1)))) (by norm_num : (0:ℝ)≤8)).trans p) f c i

variable [IsProbabilityMeasure μ]
  {ι:Type} {l:Filter ι} [l.NeBot] [l.IsCountablyGenerated]
  {W:ι→Ω→ℝ} {w:Ω→ℝ} {K:ℝ}
  (m:∀ i,AEStronglyMeasurable (W i) μ) (h:∀ i,∀ᵐ a ∂μ,‖W i a‖≤K)
  (t:∀ᵐ a ∂μ,Tendsto (fun i=>W i a) l (𝓝 (w a)))
include m h t

theorem limit_four (A:Weight μ) (a:w=A.f) {u:ι→Lp ℝ 2 μ} {x:Lp ℝ 2 μ}
    {b:ι→ℝ} {B:ℝ} (g:Tendsto u l (𝓝 x)) (y:Tendsto b l (𝓝 B))
    (v:∀ᶠ i in l,SmallFour μ (W i) (u i) (b i)) (z:A.law.mean (A.test x)=0):
    Controlled A.law (A.test x) B:=by
  subst w
  intro f c l₁ l₂
  obtain ⟨k,bk⟩:=l₂
  rw [A.expect,div_eq_zero_iff] at z
  have q:=z.resolve_right A.large.ne'
  have g₁:=mass_limit m h t
  have g₂:=first_limit m h t g
  have e:∀ᶠ i in l,8*|testMoment μ (W i) (u i) 1|<(∫ a,W i a ∂μ):=
    ((g₂.abs.const_mul 8).eventually_lt g₁) (by rw [q,abs_zero,mul_zero];exact A.large)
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
    (s.eventually ((v.and e).mono fun i p=>p.1 p.2.le f c l₁))


end UV.PhotonLimit
