import UV.LocalDiskRouche
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.LocallyConstant.Basic

/-! Actual finite zero divisors on arbitrary compact connected complex
regions.  Small disjoint interior disks and compactness replace any
assumption that the outer boundary is a circle or differentiable. -/

noncomputable section
open Set Metric Filter MeromorphicOn MeromorphicAt
open scoped Topology BigOperators

namespace UV

def compactZeroCount (f : ℂ → ℂ) (K : Set ℂ) : ℤ :=
  ∑ᶠ z : ℂ, MeromorphicOn.divisor f K z

theorem compact_meromorphic_order_finite
    {f : ℂ → ℂ} {K : Set ℂ} (hf : AnalyticOnNhd ℂ f K)
    (hconn : IsPreconnected K) (w : ℂ) (hw : w ∈ K) (hn : f w ≠ 0) :
    ∀ z : K, meromorphicOrderAt f z ≠ ⊤ := by
  apply (hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall ⟨⟨w, hw⟩, hconn⟩).mp
  refine ⟨⟨w, hw⟩, ?_⟩
  rw [(hf w hw).meromorphicOrderAt_eq, (hf w hw).analyticOrderAt_eq_zero.mpr hn]
  simp

theorem compact_divisor_zero_of_ne {f : ℂ → ℂ} {K : Set ℂ}
    (hf : AnalyticOnNhd ℂ f K) {z : ℂ} (hz : z ∈ K) (hn : f z ≠ 0) :
    MeromorphicOn.divisor f K z = 0 := by
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn hz, (hf z hz).meromorphicOrderAt_eq,
    (hf z hz).analyticOrderAt_eq_zero.mpr hn]
  rfl

theorem compact_divisor_zero_iff {f : ℂ → ℂ} {K : Set ℂ}
    (hf : AnalyticOnNhd ℂ f K) (hfinite : ∀ z : K, meromorphicOrderAt f z ≠ ⊤)
    {z : ℂ} (hz : z ∈ K) : MeromorphicOn.divisor f K z = 0 ↔ f z ≠ 0 := by
  constructor
  · intro hd
    rw [MeromorphicOn.divisor_apply hf.meromorphicOn hz] at hd
    have ho := WithTop.coe_untop₀_of_ne_top (hfinite ⟨z, hz⟩)
    rw [hd] at ho
    exact (hf z hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp ho.symm
  · exact compact_divisor_zero_of_ne hf hz

theorem compact_divisor_support_interior {f : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K)
    (hb : ∀ z ∈ frontier K, f z ≠ 0) :
    (MeromorphicOn.divisor f K).support ⊆ interior K := by
  intro z hz
  have hzK : z ∈ K := (MeromorphicOn.divisor f K).supportWithinDomain hz
  by_contra hzI
  have hzb : z ∈ frontier K := by
    rw [frontier, hK.isClosed.closure_eq]
    exact ⟨hzK, hzI⟩
  exact hz (compact_divisor_zero_of_ne hf hzK (hb z hzb))

theorem finite_disjoint_interior_disks {K S : Set ℂ}
    (hS : S.Finite) (hSI : S ⊆ interior K) :
    ∃ r : S → ℝ, (∀ z, 0 < r z ∧ closedBall (z : ℂ) (r z) ⊆ interior K) ∧
      Pairwise (fun z w : S => Disjoint (closedBall (z : ℂ) (r z)) (closedBall (w : ℂ) (r w))) := by
  obtain ⟨U, hU, hdisj⟩ := hS.t2_separation
  have hnb (z : S) : U z ∩ interior K ∈ 𝓝 (z : ℂ) :=
    inter_mem ((hU z).2.mem_nhds (hU z).1) (isOpen_interior.mem_nhds (hSI z.property))
  choose r hrpos hrsub using fun z : S => Metric.nhds_basis_closedBall.mem_iff.mp (hnb z)
  refine ⟨r, fun z => ⟨hrpos z, (hrsub z).trans inter_subset_right⟩, ?_⟩
  intro z w hzw
  exact (hdisj z.property w.property (fun h => hzw (Subtype.ext h))).mono
    ((hrsub z).trans inter_subset_left) ((hrsub w).trans inter_subset_left)

theorem compact_zero_count_disk_decomposition
    {I : Type*} [Fintype I] {K : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f K) (c : I → ℂ) (r : I → ℝ)
    (hsub : ∀ i, closedBall (c i) (r i) ⊆ K)
    (hdisj : Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))))
    (hfree : ∀ z ∈ K \ ⋃ i, ball (c i) (r i), f z ≠ 0) :
    compactZeroCount f K = ∑ i, diskZeroCount f (c i) (r i) := by
  classical
  have hd : ∀ z, MeromorphicOn.divisor f K z =
      ∑ i, MeromorphicOn.divisor f (closedBall (c i) (r i)) z := by
    intro z
    by_cases hz : ∃ i, z ∈ closedBall (c i) (r i)
    · obtain ⟨i, hi⟩ := hz
      rw [Finset.sum_eq_single i]
      · rw [MeromorphicOn.divisor_apply hf.meromorphicOn (hsub i hi),
          MeromorphicOn.divisor_apply (hf.mono (hsub i)).meromorphicOn hi]
      · intro j _ hji
        have hzj : z ∉ closedBall (c j) (r j) :=
          fun hj => Set.disjoint_left.mp (hdisj hji) hj hi
        simp [hzj]
      · simp
    · have hn : ∀ i, z ∉ closedBall (c i) (r i) := by simpa only [not_exists] using hz
      have hright : (∑ i, MeromorphicOn.divisor f (closedBall (c i) (r i)) z) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [hn i]
      rw [hright]
      by_cases hzK : z ∈ K
      · apply compact_divisor_zero_of_ne hf hzK
        apply hfree z
        refine ⟨hzK, ?_⟩
        simp only [mem_iUnion, not_exists]
        exact fun i hi => hn i (ball_subset_closedBall hi)
      · simp [hzK]
  unfold compactZeroCount diskZeroCount
  rw [finsum_congr hd]
  exact finsum_sum_comm Finset.univ
    (fun z i => MeromorphicOn.divisor f (closedBall (c i) (r i)) z)
    (fun i _ => (MeromorphicOn.divisor f (closedBall (c i) (r i))).finiteSupport
      (isCompact_closedBall (c i) (r i)))

end UV
