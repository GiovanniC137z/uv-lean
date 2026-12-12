import UV.NeutralFinishWindow
import UV.SeamResummedCubic

/-! A quantitative flat-measure comparison for the actual radial heat.
Two Green factors provide an r² gain in each half-density variable. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge UV.OpticalCurrentCone
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal NNReal Topology
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

open private greenRow greenRowFunction green_row_coe complex_green_read heatColumn heat_column_pair
  heat_column_coe heatSlope heat_factor heatRow from UV.NeutralTipHeatKernel
open private outerSol from UV.NeutralTipGreen
open private UV.SeamResummed.slope_cont UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation

private theorem green_power {r s : ℝ} (hr : r∈Ioc (0:ℝ) 1) (hs : s∈Ioc (0:ℝ) 1) :
    ‖neutralGreen r s‖≤r^2*s⁻¹ ∧ ‖neutralGreen r s‖≤s := by
  have hp := hr.1
  have hq := hs.1
  have mp : 0<max r s := lt_max_of_lt_left hp
  have lo : 0<min r s := lt_min hp hq
  have m1 : max r s≤1 := max_le hr.2 hs.2
  have up : 1≤(max r s)⁻¹ := (one_le_inv₀ mp).mpr m1
  have low := pow_le_one₀ mp.le m1 (n:=2)
  have p : 0 ≤ outerSol (max r s) := div_nonneg (sub_nonneg.mpr (low.trans up)) (by norm_num)
  have b : outerSol (max r s)≤s⁻¹ := by
    have i := inv_anti₀ hq (le_max_right r s)
    unfold outerSol
    linarith [sq_nonneg (max r s),inv_pos.mpr hq]
  unfold neutralGreen
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) p)]
  refine ⟨mul_le_mul (pow_le_pow_left₀ lo.le (min_le_left ..) 2) b p (sq_nonneg _),?_⟩
  exact (mul_le_mul (pow_le_pow_left₀ lo.le (min_le_right ..) 2) b p (sq_nonneg _)).trans_eq
    (by field_simp)

private theorem second_row {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    ‖complexNeutralGreen (greenRow r)‖≤r^2 := by
  let w := complexNeutralGreen (greenRow r)
  have bd : ∀ᵐ x ∂radialMeasure,‖w x‖≤r^2 := by
    have int : ∀ᵐ s ∂radialMeasure, s∈Ioo (0:ℝ) 1 := radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo
    filter_upwards [complex_green_read (greenRow r),int] with x hx hi
    change ‖complexNeutralGreen _ x‖ ≤ _
    rw [hx,L2.inner_def]
    refine (norm_integral_le_of_norm_le (integrable_const (r^2)) ?_).trans_eq (by
      simp [radialMeasure,measureReal_def])
    filter_upwards [green_row_coe r,green_row_coe x,int] with s a b c
    have hs : s∈Ioc (0:ℝ) 1 := ⟨c.1,c.2.le⟩
    rw [RCLike.inner_apply,norm_mul,Complex.norm_conj,a,b,greenRowFunction,if_pos ⟨hr,hs⟩,greenRowFunction,
      if_pos ⟨hi,hs⟩,Complex.norm_real,Complex.norm_real]
    exact (mul_le_mul (green_power ⟨hr.1,hr.2.le⟩ hs).1 (green_power ⟨hi.1,hi.2.le⟩ hs).2
      (norm_nonneg _) (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr c.1.le))).trans_eq
      (by field_simp [c.1.ne'])
  apply le_of_sq_le_sq _ (sq_nonneg _)
  change ‖w‖^2≤_
  rw [radial_l2_norm_sq_integral]
  have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  have le := integral_mono_ae i (integrable_const ((r^2)^2))
    (bd.mono fun _ h => pow_le_pow_left₀ (norm_nonneg _) h 2)
  simpa [integral_const,measureReal_def,radialMeasure] using le

private theorem heat_slope_bound {t : ℝ} (ht : 0<t) : ‖heatSlope t‖≤t⁻¹ := by
  apply norm_cfc_le (inv_nonneg.mpr ht.le)
  intro x hx
  have ge := spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    complex_neutral_green_isPositive) hx
  have z : inverseHeat t 0=0 := by simp [inverseHeat,expNegInvGlue.zero]
  rcases ge.eq_or_lt with rfl|pos
  · have lim : Tendsto (dslope (inverseHeat t) 0) (𝓝[<] 0) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      have l : y<0 := hy
      rw [dslope_of_ne _ l.ne,slope_def_field,z,show inverseHeat t y=0 from
        expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg l.le ht.le),sub_zero,zero_div]
    have eq := tendsto_nhds_unique ((UV.SeamResummed.slope_cont
      (UV.SeamResummed.heat_diff t) 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio 0))) lim
    rw [eq,norm_zero]
    exact (inv_pos.mpr ht).le
  rw [dslope_of_ne _ pos.ne',slope_def_field,z,sub_zero,sub_zero,inverseHeat_positive_energy pos ht,
    neg_div,exp_neg,Real.norm_of_nonneg (by positivity),div_eq_mul_inv,←mul_inv,inv_le_inv₀ (by positivity) ht]
  have g := mul_le_mul_of_nonneg_right (add_one_le_exp (t/x)) pos.le
  field_simp at g
  nlinarith

private theorem column_estimate {t r : ℝ} (ht : 0<t) (hr : r∈Ioo (0:ℝ) 1) :
    ‖heatColumn t r‖≤(t/2)⁻¹*((t/2)⁻¹*r^2) := by
  let H := heatSlope (t/2)
  let G := complexNeutralGreen
  have c : Commute G H := by
    have h := cfc_commute_cfc (fun x : ℝ => x) (dslope (inverseHeat (t/2)) 0) G
    rwa [cfc_id' ℝ G complex_neutral_green_isPositive.isSelfAdjoint] at h
  have eq : heatColumn t r=H (H (G (greenRow r))) := by
    unfold heatColumn heatRow
    rw [heat_factor]
    change (G*H) (H (greenRow r))=_
    rw [c.eq,ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply G H,c.eq]
    rfl
  rw [eq]
  have le := heat_slope_bound (half_pos ht)
  exact (H.le_of_opNorm_le le _).trans (mul_le_mul_of_nonneg_left
    ((H.le_of_opNorm_le le _).trans (mul_le_mul_of_nonneg_left (second_row hr) (by positivity))) (by positivity))

/-- A separated-time bound at both quartic tips, in the true radial
half-density coordinate. No ambient ball heat-kernel hypothesis. -/
theorem neutral_kernel_separated {δ t r s : ℝ} (hd : 0<δ) (ht : δ≤t)
    (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    ‖neutralFriedrichsKernel t r s‖≤((δ/2)/2)⁻¹^4 * r^2 * s^2 := by
  have h := half_pos (hd.trans_le ht)
  have eq : neutralFriedrichsKernel t r s=⟪heatColumn (t/2) r,heatColumn (t/2) s⟫ := by
    have de := neutral_friedrichs_kernel_compose h h hr hs
    rw [add_halves] at de
    rw [heat_column_pair,←de]
    apply integral_congr_ae
    filter_upwards [heat_column_coe (t/2) s] with x hx
    rw [hx]
  rw [eq]
  refine (norm_inner_le_norm ..).trans ((mul_le_mul (column_estimate h hr) (column_estimate h hs)
    (norm_nonneg _) (by positivity)).trans ?_)
  calc
    _ = ((t/2)/2)⁻¹^4 * r^2 * s^2 := by ring
    _ ≤ _ := by
      gcongr

end UV.OpticalPairVolume
