import UV.LogSurplus

/-! Exact coefficient and a bounded remainder after restoring the physical volume. No shell error is assumed. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



theorem physical_two_term (b : NormalReciprocalBasis) {Ω : ℝ}
    (hv : Ω*cellVolume b=(2*π)^4) (hm : 0<m) (hk : 0<κ) :
    let D := Ω/(192*π^2*κ^2)
    Tendsto (fun r => (r^2*radialVacuumLog b m κ r-D*(ell r)^3)/((ell r)^2*log (ell r)))
      (𝓝[>] (0:ℝ)) (𝓝 (3*D)) ∧
    ∃ C : ℝ, 0<C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      let L := depthLog m (sqrt (κ*r))
      |r^2*radialVacuumLog b m κ r-D*L^3-3*D*L^2*log L| ≤ C*L^2 := by
  have hc := cellVolume_pos b
  have he : Ω/(192*π^2*κ^2)=leading b κ := by
    unfold leading
    field_simp
    linarith only [hv]
  dsimp only
  rw [he]
  constructor
  · have ha := (ratio_limit (leading b κ) (costLoss b κ) (-log (2*m^2*κ))).comp ell_top
    have hz := (ratio_limit (leading b κ) (-costExtra b κ) (-log (2*m^2*κ))).comp ell_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hz ?_ ?_
    · filter_upwards [radial_gain b hm hk,ell_top.eventually_gt_atTop 1,self_mem_nhdsWithin]
        with r h h1 (hr : 0<r)
      simp only [shifted_log hm hk hr] at h
      exact div_le_div_of_nonneg_right (sub_le_sub h.1 le_rfl)
        (mul_nonneg (sq_nonneg _) (log_nonneg h1.le))
    · filter_upwards [radial_gain b hm hk,ell_top.eventually_gt_atTop 1,self_mem_nhdsWithin]
        with r h h1 (hr : 0<r)
      simp only [shifted_log hm hk hr] at h
      simp only [Function.comp_apply,liftRatio,sub_neg_eq_add]
      exact div_le_div_of_nonneg_right (sub_le_sub h.2 le_rfl)
        (mul_nonneg (sq_nonneg _) (log_nonneg h1.le))
  · let C := |costLoss b κ|+|costExtra b κ|+1
    refine ⟨C, by unfold C; positivity,?_⟩
    filter_upwards [radial_gain b hm hk] with r h
    dsimp only at h ⊢
    let L := depthLog m (sqrt (κ*r))
    have h1 : costLoss b κ ≤ C := by unfold C;linarith [le_abs_self (costLoss b κ),abs_nonneg (costExtra b κ)]
    have h2 : costExtra b κ ≤ C := by unfold C;linarith [le_abs_self (costExtra b κ),abs_nonneg (costLoss b κ)]
    rw [abs_le]
    constructor
    · linarith only [h.1,mul_le_mul_of_nonneg_right h1 (sq_nonneg L)]
    · linarith only [h.2,mul_le_mul_of_nonneg_right h2 (sq_nonneg L)]

end UV.LogProfile
