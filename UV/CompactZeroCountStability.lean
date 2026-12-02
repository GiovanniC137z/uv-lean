import UV.CompactAnalyticZeroCount

/-! Local and global stability of the actual zero count on a general
compact connected complex region.  The zero disks are constructed from
the finite divisor; compactness excludes every additional zero outside
them.  No perturbed zero, simplicity, count or continuation is assumed. -/

noncomputable section
open Set Metric Filter MeromorphicOn MeromorphicAt
open scoped Topology BigOperators

namespace UV

variable {T : Type*} [TopologicalSpace T]

theorem compact_zero_count_eventually_constant
    {K : Set ℂ} (hK : IsCompact K) (hconn : IsPreconnected K)
    (w : ℂ) (hw : w ∈ frontier K)
    (F : T → ℂ → ℂ) (hF : ∀ t, AnalyticOnNhd ℂ (F t) K)
    (hb : ∀ t z, z ∈ frontier K → F t z ≠ 0)
    (hc : ∀ t z, z ∈ K → ContinuousAt (fun p : T × ℂ => F p.1 p.2) (t,z))
    (a : T) :
    ∀ᶠ t in 𝓝 a, compactZeroCount (F t) K = compactZeroCount (F a) K := by
  classical
  have hwK : w ∈ K := by
    simpa only [hK.isClosed.closure_eq] using frontier_subset_closure hw
  have hfinite := compact_meromorphic_order_finite (hF a) hconn w hwK (hb a w hw)
  let S := (MeromorphicOn.divisor (F a) K).support
  have hS : S.Finite := (MeromorphicOn.divisor (F a) K).finiteSupport hK
  letI : Fintype S := hS.fintype
  have hSI : S ⊆ interior K := compact_divisor_support_interior hK (hF a) (hb a)
  obtain ⟨r,hr,hd⟩ := finite_disjoint_interior_disks hS hSI
  let c : S → ℂ := Subtype.val
  have hsub (i : S) : closedBall (c i) (r i) ⊆ K := (hr i).2.trans interior_subset
  let R : Set ℂ := K \ ⋃ i : S, ball (c i) (r i)
  have hRc : IsCompact R := hK.diff (isOpen_iUnion (fun _ => isOpen_ball))
  have hfree0 : ∀ z ∈ R, F a z ≠ 0 := by
    intro z hz hzero
    have hzS : z ∈ S := by
      intro hzD
      exact (compact_divisor_zero_iff (hF a) hfinite hz.1).mp hzD hzero
    exact hz.2 (mem_iUnion.mpr ⟨⟨z,hzS⟩, mem_ball_self (hr ⟨z,hzS⟩).1⟩)
  have hfree : ∀ᶠ t in 𝓝 a, ∀ z ∈ R, F t z ≠ 0 :=
    hRc.eventually_forall_of_forall_eventually
      (fun z hz => (hc a z hz.1).eventually_ne (hfree0 z hz))
  have hsmall : ∀ i : S, ∀ᶠ t in 𝓝 a,
      ∀ z ∈ sphere (c i) (r i), ‖F t z - F a z‖ < ‖F a z‖ := by
    intro i
    apply (isCompact_sphere (c i) (r i)).eventually_forall_of_forall_eventually
    intro z hz
    have hzK := hsub i (sphere_subset_closedBall hz)
    have hn : F a z ≠ 0 := by
      apply hfree0 z
      refine ⟨hzK, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro j hj
      by_cases hji : j = i
      · subst j
        exact (ne_of_lt (show dist z (c i) < r i from hj)) (show dist z (c i) = r i from hz)
      · exact Set.disjoint_left.mp (hd hji) (ball_subset_closedBall hj) (sphere_subset_closedBall hz)
    have hbase : ContinuousAt (fun p : T × ℂ => F a p.2) (a,z) :=
      (hF a z hzK).continuousAt.comp continuousAt_snd
    have hleft : ContinuousAt (fun p : T × ℂ => ‖F p.1 p.2 - F a p.2‖) (a,z) :=
      ((hc a z hzK).sub hbase).norm
    have hright : ContinuousAt (fun p : T × ℂ => ‖F a p.2‖) (a,z) := hbase.norm
    exact hleft.eventually_lt hright (by simpa only [sub_self, norm_zero] using norm_pos_iff.mpr hn)
  filter_upwards [hfree, eventually_all.mpr hsmall] with t ht hsmallt
  rw [compact_zero_count_disk_decomposition (hF t) c r hsub hd ht,
    compact_zero_count_disk_decomposition (hF a) c r hsub hd hfree0]
  apply Finset.sum_congr rfl
  intro i _
  exact disk_scalar_rouche_count (hr i).1 ((hF a).mono (hsub i)) ((hF t).mono (hsub i)) (hsmallt i)

theorem compact_zero_count_locally_constant
    {K : Set ℂ} (hK : IsCompact K) (hconn : IsPreconnected K)
    (w : ℂ) (hw : w ∈ frontier K)
    (F : T → ℂ → ℂ) (hF : ∀ t, AnalyticOnNhd ℂ (F t) K)
    (hb : ∀ t z, z ∈ frontier K → F t z ≠ 0)
    (hc : ∀ t z, z ∈ K → ContinuousAt (fun p : T × ℂ => F p.1 p.2) (t,z)) :
    IsLocallyConstant (fun t => compactZeroCount (F t) K) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr
    (compact_zero_count_eventually_constant hK hconn w hw F hF hb hc)

theorem compact_zero_count_preconnected_constant [PreconnectedSpace T]
    {K : Set ℂ} (hK : IsCompact K) (hconn : IsPreconnected K)
    (w : ℂ) (hw : w ∈ frontier K)
    (F : T → ℂ → ℂ) (hF : ∀ t, AnalyticOnNhd ℂ (F t) K)
    (hb : ∀ t z, z ∈ frontier K → F t z ≠ 0)
    (hc : ∀ t z, z ∈ K → ContinuousAt (fun p : T × ℂ => F p.1 p.2) (t,z))
    (a b : T) : compactZeroCount (F a) K = compactZeroCount (F b) K :=
  (compact_zero_count_locally_constant hK hconn w hw F hF hb hc).apply_eq_of_preconnectedSpace a b

end UV
