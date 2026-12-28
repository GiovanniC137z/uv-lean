import UV.OpticalEndpointGapWall

/-! Retain the outer Dirichlet zero in both columns of the existing separated-time heat bound. This removes any growth at the outer endpoint when dividing by the stationary profile. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Gap
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

open private UV.OpticalPairVolume.greenRow UV.OpticalPairVolume.greenRowFunction UV.OpticalPairVolume.green_row_coe UV.OpticalPairVolume.complex_green_read UV.OpticalPairVolume.heatColumn UV.OpticalPairVolume.heat_column_pair
  UV.OpticalPairVolume.heat_column_coe UV.OpticalPairVolume.heatSlope UV.OpticalPairVolume.heat_factor UV.OpticalPairVolume.heatRow from UV.NeutralTipHeatKernel
open private UV.OpticalPairVolume.green_power UV.OpticalPairVolume.heat_slope_bound from UV.ClosedFinishKernel
theorem wall_second {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    ‖complexNeutralGreen (UV.OpticalPairVolume.greenRow r)‖≤(wall r) := by
  let w := complexNeutralGreen (UV.OpticalPairVolume.greenRow r)
  have bd : ∀ᵐ x ∂radialMeasure,‖w x‖≤(wall r) := by
    have int : ∀ᵐ s ∂radialMeasure, s∈Ioo (0:ℝ) 1 := radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo
    filter_upwards [UV.OpticalPairVolume.complex_green_read (UV.OpticalPairVolume.greenRow r),int] with x hx hi
    change ‖complexNeutralGreen _ x‖ ≤ _
    rw [hx,L2.inner_def]
    refine (norm_integral_le_of_norm_le (integrable_const ((wall r))) ?_).trans_eq (by
      simp [radialMeasure,measureReal_def])
    filter_upwards [UV.OpticalPairVolume.green_row_coe r,UV.OpticalPairVolume.green_row_coe x,int] with s a b c
    have hs : s∈Ioc (0:ℝ) 1 := ⟨c.1,c.2.le⟩
    rw [RCLike.inner_apply,norm_mul,Complex.norm_conj,a,b,UV.OpticalPairVolume.greenRowFunction,if_pos ⟨hr,hs⟩,UV.OpticalPairVolume.greenRowFunction,
      if_pos ⟨hi,hs⟩,Complex.norm_real,Complex.norm_real]
    exact (mul_le_mul (green_both hr c).2 (UV.OpticalPairVolume.green_power ⟨hi.1,hi.2.le⟩ hs).2
      (norm_nonneg _) (mul_nonneg (wall_pos hr).le (inv_nonneg.mpr c.1.le))).trans_eq
      (by field_simp [c.1.ne'])
  apply le_of_sq_le_sq _ (wall_pos hr).le
  change ‖w‖^2≤_
  rw [radial_l2_norm_sq_integral]
  have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  have le := integral_mono_ae i (integrable_const (((wall r))^2))
    (bd.mono fun _ h => pow_le_pow_left₀ (norm_nonneg _) h 2)
  simpa [integral_const,measureReal_def,radialMeasure] using le

theorem wall_column {t r : ℝ} (ht : 0<t) (hr : r∈Ioo (0:ℝ) 1) :
    ‖UV.OpticalPairVolume.heatColumn t r‖≤(t/2)⁻¹*((t/2)⁻¹*(wall r)) := by
  let H := UV.OpticalPairVolume.heatSlope (t/2)
  let G := complexNeutralGreen
  have c : Commute G H := by
    have h := cfc_commute_cfc (fun x : ℝ => x) (dslope (inverseHeat (t/2)) 0) G
    rwa [cfc_id' ℝ G complex_neutral_green_isPositive.isSelfAdjoint] at h
  have eq : UV.OpticalPairVolume.heatColumn t r=H (H (G (UV.OpticalPairVolume.greenRow r))) := by
    unfold UV.OpticalPairVolume.heatColumn UV.OpticalPairVolume.heatRow
    rw [UV.OpticalPairVolume.heat_factor]
    change (G*H) (H (UV.OpticalPairVolume.greenRow r))=_
    rw [c.eq,ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply G H,c.eq]
    rfl
  rw [eq]
  have le := UV.OpticalPairVolume.heat_slope_bound (half_pos ht)
  exact (H.le_of_opNorm_le le _).trans (mul_le_mul_of_nonneg_left
    ((H.le_of_opNorm_le le _).trans (mul_le_mul_of_nonneg_left (wall_second hr) (by positivity))) (by positivity))

theorem wall_kernel {δ t r s : ℝ} (hd : 0<δ) (ht : δ≤t)
    (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    ‖neutralFriedrichsKernel t r s‖≤((δ/2)/2)⁻¹^4 * wall r * wall s := by
  have h := half_pos (hd.trans_le ht)
  have eq : neutralFriedrichsKernel t r s=⟪UV.OpticalPairVolume.heatColumn (t/2) r,UV.OpticalPairVolume.heatColumn (t/2) s⟫ := by
    have de := neutral_friedrichs_kernel_compose h h hr hs
    rw [add_halves] at de
    rw [UV.OpticalPairVolume.heat_column_pair,←de]
    apply integral_congr_ae
    filter_upwards [UV.OpticalPairVolume.heat_column_coe (t/2) s] with x hx
    rw [hx]
  rw [eq]
  have r0:=(wall_pos hr).le
  have s0:=(wall_pos hs).le
  refine (norm_inner_le_norm ..).trans ((mul_le_mul (wall_column h hr) (wall_column h hs)
    (norm_nonneg _) (by positivity)).trans ?_)
  calc
    _ = ((t/2)/2)⁻¹^4 * wall r * wall s := by ring
    _ ≤ _ := by
      gcongr

end Gap

end UV.OpticalMoment
