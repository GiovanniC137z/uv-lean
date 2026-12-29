import UV.CompactProbabilityLimit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import UV.ZeroKuboVacCharacteristic

/-! Upgrade a common compact-law cluster filter to a genuine subsequence. A countable family suffices here since the compact model uses only a countable set of clipped coordinates. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory


theorem approximate {Y:Type*} [PseudoMetricSpace Y] {u:ℕ→Y} {y:Y}
    (h:∀ ε:ℝ,0<ε→∃ v:ℕ→Y,∃ z:Y,Tendsto v atTop (𝓝 z) ∧
      (∀ n,dist (u n) (v n)≤ε) ∧ dist y z≤ε):Tendsto u atTop (𝓝 y):=by
  refine Metric.tendsto_nhds.mpr fun ε p=>?_
  obtain ⟨v,z,t,b,a⟩:=h (ε/3) (by linarith)
  filter_upwards [Metric.tendsto_nhds.mp t (ε/3) (by linarith)] with n g
  linarith [b n,dist_triangle (u n) (v n) y,dist_triangle_right (v n) y z]

open TopologicalSpace
variable {K:Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

omit [T2Space K] in
theorem compare (μ:Measure K) [IsProbabilityMeasure μ] (f g:C(K,ℝ)):
    dist (∫ x,f x ∂μ) (∫ x,g x ∂μ) ≤ dist f g:=by
  have h:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun x=>f x-g x)
    (C:=dist f g) (ae_of_all _ (fun x=>by
      rw [←dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist _))
  rw [integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))] at h
  simpa [dist_eq_norm,Measure.real] using h

theorem sequential [SecondCountableTopology K] (μ:ℕ→Measure K)
    [∀ n,IsProbabilityMeasure (μ n)]:
    ∃ r:ℕ→ℕ,StrictMono r ∧ ∃ ν:Measure K,IsProbabilityMeasure ν ∧
      ∀ f:C(K,ℝ),Tendsto (fun n=>∫ x,f x ∂μ (r n)) atTop (𝓝 (∫ x,f x ∂ν)):=by
  obtain ⟨ν,l,p,h,b,t⟩:=UV.compact_probability_limit μ
  obtain ⟨a,d⟩:=exists_dense_seq C(K,ℝ)
  let u (n:ℕ) (i:ℕ):=∫ x,a i x ∂μ n
  let y (i:ℕ):=∫ x,a i x ∂ν
  have w:Tendsto u l (𝓝 y):=tendsto_pi_nhds.mpr fun i=>t (a i)
  obtain ⟨r,s,v⟩:=subseq_tendsto_of_neBot (u:=u) (f:=𝓝 y)
    ((show (map u l).NeBot from inferInstance).mono (show map u l≤𝓝 y ⊓ map u atTop from le_inf w (map_mono b)))
  refine ⟨r,s,ν,p,fun f=>approximate fun ε e=>?_⟩
  obtain ⟨i,hi⟩:=Metric.denseRange_iff.mp d f ε e
  refine ⟨_,_,tendsto_pi_nhds.mp v i,fun n=>?_,?_⟩
  · exact (compare (μ (r n)) f (a i)).trans hi.le
  exact (compare ν f (a i)).trans hi.le


end UV.PhotonLimit
