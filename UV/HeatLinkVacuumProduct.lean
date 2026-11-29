import UV.HeatLinkFreeDeterminant
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! The convergent full spin determinant at every positive depth. All
cutoffs directed by inclusion have the same product. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace UV.HeatLinkDeterminant

theorem modeLog_nonneg (m σ : ℝ) (k : OSFourSpace) : 0 ≤ modeLog m σ k :=
  log_nonneg (le_add_of_nonneg_right (by positivity))

theorem modeLog_antitone (m : ℝ) {σ τ : ℝ} (hσ : 0≤σ) (hστ : σ≤τ) (k : OSFourSpace) :
    modeLog m τ k ≤ modeLog m σ k := by
  apply log_le_log (by positivity)
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ hστ 2) (sq_nonneg ‖k‖)
  linarith

theorem modeLog_summable (b : NormalReciprocalBasis) {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) :
    Summable (fun k : NormalReciprocalLattice b => modeLog m σ k) := by
  have hp : 0<π^2/(12*cellVolume b) := by have := cellVolume_pos b; positivity
  have hev := (free_log_asymptotic b hm).eventually_const_lt hp
  have hlt : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ<σ := (tendsto_id.mono_left nhdsWithin_le_nhds :
    Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0)).eventually_lt_const hσ
  have hpos : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0<τ := self_mem_nhdsWithin
  obtain ⟨τ,hτ,hsmall,hgood⟩ := (hpos.and (hlt.and hev)).exists
  have hsum : Summable (fun k : NormalReciprocalLattice b => modeLog m τ k) := by
    by_contra hn
    simp only [freeLog,tsum_eq_zero_of_not_summable hn,mul_zero,lt_self_iff_false] at hgood
  exact Summable.of_nonneg_of_le (fun k => modeLog_nonneg ..) (fun k => modeLog_antitone m (le_of_lt hτ) hsmall.le k) hsum

theorem freeLog_antitone (b : NormalReciprocalBasis) {m σ τ : ℝ} (hm : 0<m) (hσ : 0<σ) (hστ : σ≤τ) :
    freeLog b m τ ≤ freeLog b m σ := by
  exact mul_le_mul_of_nonneg_left ((modeLog_summable b hm (hσ.trans_le hστ)).tsum_le_tsum
    (fun k => modeLog_antitone m hσ.le hστ k) (modeLog_summable b hm hσ)) (by norm_num)

theorem freeLog_pos (b : NormalReciprocalBasis) {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) :
    0<freeLog b m σ := by
  let k : NormalReciprocalLattice b := ⟨b 0, Submodule.subset_span ⟨0,rfl⟩⟩
  have hk : ‖(k:OSFourSpace)‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero 0)
  have hmode : 0<modeLog m σ k := log_pos (lt_add_of_pos_right 1 (by positivity))
  exact mul_pos (by norm_num : 0 < (2:ℝ)) (hmode.trans_le
    ((modeLog_summable b hm hσ).le_tsum k (fun i _ => modeLog_nonneg ..)))

theorem full_spin_product (b : NormalReciprocalBasis) {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) :
    HasProd (fun k : NormalReciprocalLattice b =>
      (1+‖(k:OSFourSpace)‖^2/m^2*exp (-2*σ^2*‖(k:OSFourSpace)‖^2))^2) (exp (freeLog b m σ)) := by
  apply Real.hasProd_of_hasSum_log (fun _ => by positivity)
  simpa only [freeLog,log_pow,Nat.cast_ofNat,modeLog] using (modeLog_summable b hm hσ).hasSum.mul_left 2

end UV.HeatLinkDeterminant
