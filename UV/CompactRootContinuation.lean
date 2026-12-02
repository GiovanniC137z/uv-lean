import UV.CompactZeroCountStability

/-! Unique simple root continuation on any compact connected filled
region.  Count one is derived from the original simple baseline zero;
compactness then proves continuity of the uniquely selected root. -/

noncomputable section
open Set Filter Metric MeromorphicOn MeromorphicAt
open scoped Topology

namespace UV

theorem compact_zero_count_one_unique_simple
    {K : Set ℂ} (hK : IsCompact K) (hconn : IsPreconnected K)
    (w : ℂ) (hw : w ∈ frontier K) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f K) (hb : ∀ z ∈ frontier K, f z ≠ 0)
    (hcount : compactZeroCount f K = 1) :
    ∃ z ∈ interior K, f z = 0 ∧ deriv f z ≠ 0 ∧ ∀ y ∈ K, f y = 0 → y = z := by
  let D := MeromorphicOn.divisor f K
  have hwK : w ∈ K := by
    simpa only [hK.isClosed.closure_eq] using frontier_subset_closure hw
  have hfinite := compact_meromorphic_order_finite hf hconn w hwK (hb w hw)
  obtain ⟨z,hz,honly⟩ := disk_finsum_one_single D (D.finiteSupport hK) hf.divisor_nonneg hcount
  have hzs : z ∈ D.support := by change D z ≠ 0; omega
  have hzK : z ∈ K := D.supportWithinDomain hzs
  have horder : meromorphicOrderAt f z = (1 : ℤ) := by
    have ho := WithTop.coe_untop₀_of_ne_top (hfinite ⟨z,hzK⟩)
    have hd : (meromorphicOrderAt f z).untop₀ = 1 := by
      simpa only [D, MeromorphicOn.divisor_apply hf.meromorphicOn hzK] using hz
    rw [hd] at ho
    exact ho.symm
  obtain ⟨hzero,hsimple⟩ := disk_simple_of_order_one (hf z hzK) horder
  refine ⟨z,compact_divisor_support_interior hK hf hb hzs,hzero,hsimple,?_⟩
  intro y hy hyzero
  by_contra hyz
  exact (compact_divisor_zero_iff hf hfinite hy).mp (honly y hyz) hyzero

theorem compact_zero_count_of_unique_simple
    {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f K) (hb : ∀ z ∈ frontier K, f z ≠ 0)
    (z : ℂ) (hz : z ∈ interior K) (hzero : f z = 0) (hsimple : deriv f z ≠ 0)
    (honly : ∀ y ∈ interior K, f y = 0 → y = z) : compactZeroCount f K = 1 := by
  classical
  let D := MeromorphicOn.divisor f K
  have hDz : D z = 1 := by
    rw [show D z = (meromorphicOrderAt f z).untop₀ from
      MeromorphicOn.divisor_apply hf.meromorphicOn (interior_subset hz),
      disk_order_one_of_simple (hf z (interior_subset hz)) hzero hsimple]
    rfl
  have hother : ∀ y, y ≠ z → D y = 0 := by
    intro y hyz
    by_cases hy : y ∈ K
    · apply compact_divisor_zero_of_ne hf hy
      by_cases hyI : y ∈ interior K
      · exact fun hzero => hyz (honly y hyI hzero)
      · have hyb : y ∈ frontier K := by
          rw [frontier, hK.isClosed.closure_eq]
          exact ⟨hy,hyI⟩
        exact hb y hyb
    · simp [D,hy]
  unfold compactZeroCount
  change (∑ᶠ y, D y) = 1
  rw [finsum_eq_sum_of_support_subset (s := {z})]
  · simpa only [Finset.sum_singleton] using hDz
  · intro y hy
    have : y = z := by by_contra hyz; exact hy (hother y hyz)
    simpa only [Finset.mem_coe, Finset.mem_singleton] using this

theorem compact_unique_zero_continuous
    {T : Type*} [TopologicalSpace T] {K : Set ℂ} (hK : IsCompact K)
    (F : T → ℂ → ℂ)
    (hc : ∀ t z, z ∈ K → ContinuousAt (fun p : T × ℂ => F p.1 p.2) (t,z))
    (root : T → ℂ) (hmem : ∀ t, root t ∈ K) (hzero : ∀ t, F t (root t) = 0)
    (hunique : ∀ t z, z ∈ K → F t z = 0 → z = root t) : Continuous root := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt, tendsto_def]
  intro O hO
  obtain ⟨V,hVO,hV,hVa⟩ := _root_.mem_nhds_iff.mp hO
  have hfree : ∀ z ∈ K \ V, F a z ≠ 0 := by
    intro z hz hzero
    have he := hunique a z hz.1 hzero
    exact hz.2 (he.symm ▸ hVa)
  have hevent : ∀ᶠ t in 𝓝 a, ∀ z ∈ K \ V, F t z ≠ 0 :=
    (hK.diff hV).eventually_forall_of_forall_eventually
      (fun z hz => (hc a z hz.1).eventually_ne (hfree z hz))
  filter_upwards [hevent] with t ht
  apply hVO
  by_contra htV
  exact ht (root t) ⟨hmem t,htV⟩ (hzero t)

theorem compact_unique_simple_root_family
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {K : Set ℂ} (hK : IsCompact K) (hconn : IsPreconnected K)
    (w : ℂ) (hw : w ∈ frontier K)
    (F : T → ℂ → ℂ) (hF : ∀ t, AnalyticOnNhd ℂ (F t) K)
    (hb : ∀ t z, z ∈ frontier K → F t z ≠ 0)
    (hc : ∀ t z, z ∈ K → ContinuousAt (fun p : T × ℂ => F p.1 p.2) (t,z))
    (a : T) (z : ℂ) (hz : z ∈ interior K) (hzero : F a z = 0)
    (hsimple : deriv (F a) z ≠ 0)
    (honly : ∀ y ∈ interior K, F a y = 0 → y = z) :
    ∃ root : T → ℂ, Continuous root ∧ root a = z ∧
      ∀ t, root t ∈ interior K ∧ F t (root t) = 0 ∧ deriv (F t) (root t) ≠ 0 ∧
        ∀ y ∈ K, F t y = 0 → y = root t := by
  have hcount0 := compact_zero_count_of_unique_simple hK (hF a) (hb a) z hz hzero hsimple honly
  have hcount (t : T) : compactZeroCount (F t) K = 1 :=
    (compact_zero_count_preconnected_constant hK hconn w hw F hF hb hc t a).trans hcount0
  choose root hmem hrootzero hrootderiv hrootunique using fun t =>
    compact_zero_count_one_unique_simple hK hconn w hw (hF t) (hb t) (hcount t)
  refine ⟨root,compact_unique_zero_continuous hK F hc root
    (fun t => interior_subset (hmem t)) hrootzero hrootunique,?_,?_⟩
  · exact (hrootunique a z (interior_subset hz) hzero).symm
  · intro t
    exact ⟨hmem t,hrootzero t,hrootderiv t,hrootunique t⟩

end UV
