import UV.ZeroKuboTiltedTest

/-! Extension of a uniform covariance estimate on cylinder tests to all linear probes of finite free covariance. The weight stays fixed in the L² extension. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : Type} {X : Ω → I → ℝ} (hx : MeasurePreserving X μ (white I))
    {W : Ω → ℝ} {C δ : ℝ} (hw : AEStronglyMeasurable W μ)
    (hb : ∀ᵐ x ∂μ, ‖W x‖≤C)

include hw hb in
theorem comparison_closure {u : I → ℝ} (hu : Summable (fun i => u i^2))
    (h : ∀ s, Between δ (cost s u) (variance μ W (fun x => cylinder s u (X x)))) :
    Between δ (∑' i,u i^2) (variance μ W (isonormal hx u)) := by
  apply between_limit hu.hasSum
    (((variance_cont hw hb).tendsto (isonormal hx u)).comp (summand_summable hx u hu).hasSum)
  refine Eventually.of_forall fun s => ?_
  change Between δ (cost s u) (variance μ W (∑ i∈s,summand hx u i : Lp ℝ 2 μ))
  rw [variance_ae W (partial_ae hx u s)]
  exact h s

theorem moments_le_two {Y : Ω → ℝ} (h : MemLp Y 2 μ) :
    ∀ j : ℕ, j≤2 → Integrable (fun x => Y x^j) μ := by
  intro j hj
  interval_cases j
  · simpa using (integrable_const (μ:=μ) (1:ℝ))
  · simpa using h.integrable (by norm_num)
  simp_rw [sq]
  exact h.integrable_mul h

variable {α : Type*} {l : Filter α} [l.NeBot] [l.IsCountablyGenerated]

include hx in
theorem cut_test {W' : α → Ω → ℝ} (h' : ∀ i,AEStronglyMeasurable (W' i) μ)
    (b' : ∀ i, ∀ᵐ x ∂μ, ‖W' i x‖≤C)
    (hp : (∫ x,W x ∂μ) ≠ 0)
    (he : ∀ᵐ x ∂μ,Tendsto (fun i => W' i x) l (𝓝 (W x)))
    (s : Finset I) (u : I → ℝ)
    (h : ∀ᶠ i in l, Between δ (cost s u) (variance μ (W' i) (fun x => cylinder s u (X x)))) :
    Between δ (cost s u) (variance μ W (fun x => cylinder s u (X x))) :=
  between_limit tendsto_const_nhds
    (weight_limit (moments_le_two (cylinder_lp hx s u)) h' b' hp he) h

end UV.SlabPhoton
