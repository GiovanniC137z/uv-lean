import UV.MovingSeamMaxIntegral
import UV.MovingSeamMaxFloor

/-! A deterministic proof of convergence of the weighted sums at every point of the slab, using uniform continuity of the observed path. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
namespace Weight
variable (h : Weight T)

theorem sum_error (ht : 0 < T) {u : ℝ → ℝ} (hu : Continuous u) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ k, k ≤ 2^m →
    |h.approx m u k - h.primitive u (stamp T m false k)| ≤ h.rate * ε * T := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hu.continuousOn (s:=Icc (0:ℝ) T))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp huc ε he
  filter_upwards [(UV.OpticalMoment.tick_zero T).eventually (gt_mem_nhds hδ)] with m hm
  intro k hk
  rw [h.difference hu]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g:=fun _ => h.rate * ε * tick T m) ?_) ?_
  · intro i hi
    have hi' := (Finset.mem_range.mp hi).trans_le hk
    have hx := stamp_mem ht m false hi'.le
    have hy := stamp_mem ht m false (Nat.succ_le_of_lt hi')
    have hz : stamp T m false i ≤ stamp T m false (i+1) :=
      sub_nonneg.mp ((stamp_succ _ _ _).symm ▸ (tick_pos ht m).le)
    rw [←Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=h.rate*ε) ?_).trans_eq ?_
    · intro r hr
      rw [uIoc_of_le hz] at hr
      have hs : r ∈ Icc (0:ℝ) T := ⟨hx.1.trans hr.1.le,hr.2.trans hy.2⟩
      have hw : dist r (stamp T m false (i+1)) < δ := by
        rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.2)]
        exact (sub_le_sub_left hr.1.le _).trans_lt ((stamp_succ _ _ _).trans_lt hm)
      rw [←mul_sub,norm_mul]
      exact mul_le_mul (h.rate_bound _ hs) (by simpa only [atNode,dist_eq_norm] using
        (hd r hs _ hy hw).le) (norm_nonneg _) h.rate_nn
    rw [stamp_succ,abs_of_pos (tick_pos ht m)]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_left_comm,stamp_count]
  exact mul_le_mul_of_nonneg_left (stamp_mem ht m false hk).2 (mul_nonneg h.rate_nn he.le)

theorem approximates (ht : 0 < T) {u : ℝ → ℝ} (hu : Continuous u) {t : ℝ} (h₀ : t ∈ Icc (0:ℝ) T) :
    Tendsto (fun m => h.approx m u (indexAt T m t)) atTop (𝓝 (h.primitive u t)) := by
  have h1 := (h.continuous_primitive hu).continuousAt.tendsto.comp (reaches ht h₀)
  have h2 : Tendsto (fun m => h.approx m u (indexAt T m t) -
      h.primitive u (stamp T m false (indexAt T m t))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    have hr := h.rate_nn
    have hc : 0 < h.rate*T + 1 := by positivity
    filter_upwards [h.sum_error ht hu (div_pos he hc)] with m hm
    rw [Real.dist_eq,sub_zero]
    refine (hm _ (index_le ht h₀ m)).trans_lt ?_
    field_simp
    linarith
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using h2.add h1

end Weight

end UV.MovingChargedDepth.Maximal
