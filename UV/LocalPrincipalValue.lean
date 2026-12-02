import UV.LocalPlemelj

/-! Identification of the regular divided-difference functional with the
actual symmetrically truncated Cauchy principal value. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval

namespace UV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def localPVTruncated (R δ : ℝ) (φ : ℝ → E) : E :=
  (∫ x in -R..-δ, (x⁻¹ : ℝ) • φ x) +
    ∫ x in δ..R, (x⁻¹ : ℝ) • φ x

theorem localPVTruncated_regular {R δ : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R)
    {φ : ℝ → E} (hc : ContinuousOn φ (Icc (-R) R))
    (hd : DifferentiableAt ℝ φ 0) :
    localPVTruncated R δ φ =
      (∫ x in -R..-δ, dslope φ 0 x) + ∫ x in δ..R, dslope φ 0 x := by
  have hR : 0 < R := hδ.trans_le hδR
  have hds := (continuousOn_dslope (Icc_mem_nhds (neg_neg_of_pos hR) hR)).mpr ⟨hc, hd⟩
  have hneg : ContinuousOn (fun x : ℝ => x⁻¹) (Icc (-R) (-δ)) := by
    apply continuousOn_id.inv₀
    intro x hx
    change x ≠ 0
    linarith [hx.2]
  have hpos : ContinuousOn (fun x : ℝ => x⁻¹) (Icc δ R) := by
    apply continuousOn_id.inv₀
    intro x hx
    change x ≠ 0
    linarith [hx.1]
  have hn : IntervalIntegrable (dslope φ 0) volume (-R) (-δ) :=
    (hds.mono (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable_of_Icc
      (by linarith)
  have hp : IntervalIntegrable (dslope φ 0) volume δ R :=
    (hds.mono (by intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable_of_Icc hδR
  have he (x : ℝ) (hx : x ≠ 0) :
      (x⁻¹ : ℝ) • φ x = dslope φ 0 x + (x⁻¹ : ℝ) • φ 0 := by
    rw [dslope_of_ne _ hx, slope_def_module, sub_zero, smul_sub]
    abel
  have hni : (∫ x in -R..-δ, (x⁻¹ : ℝ) • φ x) =
      (∫ x in -R..-δ, dslope φ 0 x) + (∫ x in -R..-δ, x⁻¹) • φ 0 := by
    calc
      _ = ∫ x in -R..-δ, dslope φ 0 x + (x⁻¹ : ℝ) • φ 0 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by linarith : -R ≤ -δ)] at hx
        exact he x (by linarith [hx.2])
      _ = _ := by rw [intervalIntegral.integral_add hn ((hneg.smul continuousOn_const).intervalIntegrable_of_Icc (by linarith)),
        intervalIntegral.integral_smul_const]
  have hpi : (∫ x in δ..R, (x⁻¹ : ℝ) • φ x) =
      (∫ x in δ..R, dslope φ 0 x) + (∫ x in δ..R, x⁻¹) • φ 0 := by
    calc
      _ = ∫ x in δ..R, dslope φ 0 x + (x⁻¹ : ℝ) • φ 0 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hδR] at hx
        exact he x (by linarith [hx.1])
      _ = _ := by rw [intervalIntegral.integral_add hp ((hpos.smul continuousOn_const).intervalIntegrable_of_Icc hδR),
        intervalIntegral.integral_smul_const]
  have hcancel : (∫ x in -R..-δ, x⁻¹) = -(∫ x in δ..R, x⁻¹) := by
    have hh := intervalIntegral.integral_comp_neg (fun x : ℝ => x⁻¹) (a := δ) (b := R)
    simpa only [inv_neg, intervalIntegral.integral_neg] using hh.symm
  unfold localPVTruncated
  rw [hni, hpi, hcancel, neg_smul]
  abel

theorem localPrincipalValue_eq_symmetric_limit {R : ℝ} (hR : 0 < R)
    {φ : ℝ → E} (hc : ContinuousOn φ (Icc (-R) R))
    (hd : DifferentiableAt ℝ φ 0) :
    Tendsto (fun δ : ℝ => localPVTruncated R δ φ) (𝓝[>] 0)
      (𝓝 (localPrincipalValue R φ)) := by
  have hds := (continuousOn_dslope (Icc_mem_nhds (neg_neg_of_pos hR) hR)).mpr ⟨hc, hd⟩
  have hi : IntegrableOn (dslope φ 0) (uIcc (-R) R) := by
    rw [uIcc_of_le (by linarith : -R ≤ R)]
    exact hds.integrableOn_Icc
  have hzero : (0 : ℝ) ∈ uIcc (-R) R := by
    rw [uIcc_of_le (by linarith : -R ≤ R)]
    constructor <;> linarith
  have hnhds : uIcc (-R) R ∈ 𝓝 (0 : ℝ) := by
    rw [uIcc_of_le (by linarith : -R ≤ R)]
    exact Icc_mem_nhds (by linarith) hR
  have hl := ((intervalIntegral.continuousOn_primitive_interval hi) 0 hzero).continuousAt hnhds
  have hr := ((intervalIntegral.continuousOn_primitive_interval_left hi) 0 hzero).continuousAt hnhds
  have hn0 : Tendsto (fun δ : ℝ => -δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_id.mono_left
      (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)).neg
  have ht := (hl.tendsto.comp hn0).add
    (hr.tendsto.mono_left (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have hsum : (∫ x in -R..0, dslope φ 0 x) + (∫ x in 0..R, dslope φ 0 x) =
      localPrincipalValue R φ := by
    exact intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable.mono_set (by intro x hx; simp only [mem_uIcc] at *; constructor; grind))
      (hi.intervalIntegrable.mono_set (by intro x hx; simp only [mem_uIcc] at *; constructor; grind))
  change Tendsto (fun δ : ℝ => (∫ x in -R..-δ, dslope φ 0 x) +
      ∫ x in δ..R, dslope φ 0 x) (𝓝[>] 0)
      (𝓝 ((∫ x in -R..0, dslope φ 0 x) + ∫ x in 0..R, dslope φ 0 x)) at ht
  rw [hsum] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds]
    with δ hδ hδR
  exact (localPVTruncated_regular hδ hδR.le hc hd).symm

end UV
