import UV.MovingVerdict
import UV.HeatLinkCollarDeterminant

/-! At and above the half-power threshold the actual determinant beats every fixed shell cost, uniformly over the whole shell. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable {u χ : ℝ → ℝ} {d : ℝ}


open UV.HeatLinkDeterminant UV.CollarEigenmode
variable {m κ α : ℝ}

theorem beats (B : NormalReciprocalBasis) (hm : 0<m) (hk : 0<κ) (ha : 1/2≤α) (C : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),∀ y∈Icc h (2*h),
      (2*C+1)/h ≤ radialVacuumLog B m κ (y^α) := by
  obtain ⟨a,c,_,hc,hb⟩ := radialVacuumLog_envelopes B hm hk
  have hp : 0<α := by linarith
  have ht : Tendsto (fun y : ℝ => 1-log (y^α)) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [self_mem_nhdsWithin,tendsto_log_nhdsGT_zero.eventually_le_atBot ((1-t)/α)]
      with y (hy : 0<y) h
    rw [log_rpow hy]
    linarith only [(le_div_iff₀ hp).mp h]
  obtain ⟨δ,hδ,hD⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((ht.eventually_ge_atTop (2*(2*C+1)/c)).and (ht.eventually_ge_atTop 1))
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ),Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)]
    with h h1 h2
  intro y hy
  have hy0 := h1.1.trans_le hy.1
  have hy1 : y≤1 := by linarith [hy.2,h2.2]
  obtain ⟨h3,h4⟩ := hD (show y∈Ioc (0:ℝ) δ from ⟨hy0,by linarith [hy.2,h1.2]⟩)
  have hy' := Real.rpow_pos_of_pos hy0 α
  have H := (hb (y^α) ⟨hy', rpow_le_one hy0.le hy1 hp.le⟩).1
  have hs : (y^α)^2≤2*h := by
    rw [←rpow_mul_natCast hy0.le]
    exact (rpow_le_rpow_of_exponent_ge hy0 hy1 (show 1≤α*↑(2:ℕ) by norm_num;linarith)).trans
      (by rw [rpow_one]; exact hy.2)
  refine le_trans ?_ H
  unfold logWeight
  have ht3 := pow_le_pow_right₀ h4 (by decide : (1:ℕ)≤3)
  rw [pow_one] at ht3
  calc
    _ ≤ c/(2*h)*(1-log (y^α))^3 := by
      have hh := h1.1
      field_simp
      linarith only [(div_le_iff₀ hc).mp (h3.trans ht3)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc.le
      (sq_pos_of_pos hy') hs) (pow_nonneg (by linarith only [h4]) _)

end UV.MovingCollar
