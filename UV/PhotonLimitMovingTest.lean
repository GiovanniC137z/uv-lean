import UV.PhotonLimitFour
import UV.PhotonLimitReweight

/-! Removing the photon projections while also moving the probe in the free Gaussian L² norm. In particular, control of the projected mean requires no symmetry of the projection. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable [IsProbabilityMeasure μ]
  {ι:Type} {l:Filter ι} [l.NeBot] [l.IsCountablyGenerated]
  {W:ι→Ω→ℝ} {w:Ω→ℝ} {K:ℝ}
  (m:∀ i,AEStronglyMeasurable (W i) μ) (h:∀ i,∀ᵐ a ∂μ,‖W i a‖≤K)
  (t:∀ᵐ a ∂μ,Tendsto (fun i=>W i a) l (𝓝 (w a)))
include m h t


omit [l.NeBot] in
theorem mass_limit:
    Tendsto (fun i=>∫ a,W i a ∂μ) l (𝓝 (∫ a,w a ∂μ)):=
  tendsto_integral_filter_of_dominated_convergence (fun _=>K)
    (.of_forall m) (.of_forall h) (integrable_const _) t

omit [l.NeBot] [IsProbabilityMeasure μ] in
theorem tested_limit {x:Ω→ℝ} (g:Integrable x μ):
    Tendsto (fun i=>∫ a,x a*W i a ∂μ) l (𝓝 (∫ a,x a*w a ∂μ)):=by
  apply tendsto_integral_filter_of_dominated_convergence (fun a=>‖x a‖*K)
    (.of_forall fun i=>g.1.mul (m i)) _ (g.norm.mul_const K)
  · exact t.mono fun _ p=>tendsto_const_nhds.mul p
  exact .of_forall fun i=>(h i).mono fun _ p=>by
    rw [Pi.mul_apply,norm_mul];exact mul_le_mul_of_nonneg_left p (norm_nonneg _)

omit [l.NeBot] in
theorem first_limit {u:ι→Lp ℝ 2 μ} {x:Lp ℝ 2 μ} (g:Tendsto u l (𝓝 x)):
    Tendsto (fun i=>testMoment μ (W i) (u i) 1) l (𝓝 (testMoment μ w x 1)):=by
  let D:Law:=⟨Ω,_,μ,inferInstance⟩
  let z (i:ι):D.H:=(MemLp.of_bound (p:=2) (m i) K (h i)).toLp _
  let a (i:ι):=⟪u i-x,z i⟫
  have p:Tendsto a l (𝓝 0):=by
    have v:Tendsto (fun i=>‖u i-x‖*max K 0) l (𝓝 0):=by
      simpa using (g.sub (tendsto_const_nhds (x:=x))).norm.mul_const (max K 0)
    apply squeeze_zero_norm _ v
    intro i
    refine (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have b:=Lp.norm_le_of_ae_bound (f:=z i) (le_max_right K 0) (by
      filter_upwards [(MemLp.of_bound (p:=2) (m i) K (h i)).coeFn_toLp,h i] with w d b
      rw [show z i w=W i w from d];exact b.trans (le_max_left ..))
    simpa [measureUnivNNReal] using b
  have f (i:ι):testMoment μ (W i) (u i) 1=a i+∫ w,x w*W i w ∂μ:=by
    have pair (y:Lp ℝ 2 μ):testMoment μ (W i) y 1=⟪y,z i⟫:=by
      rw [D.pair,testMoment]
      apply integral_congr_ae
      filter_upwards [(MemLp.of_bound (p:=2) (m i) K (h i)).coeFn_toLp] with w d
      rw [show z i w=W i w from d,pow_one]
    change _=a i+∫ w,x w*W i w ∂μ
    have r:=pair x
    simp only [testMoment,pow_one] at r
    rw [r,pair]
    unfold a
    rw [inner_sub_left,sub_add_cancel]
  simp_rw [f]
  simpa [testMoment] using p.add (tested_limit m h t (D.first x))


end UV.PhotonLimit
