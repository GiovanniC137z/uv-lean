import UV.ContinueWilsonVisitSource

/-! Fixed nonzero boundary probes see the harmonic conditional mean.
Two boundary legs multiply the response by its squared transfer. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Topology
namespace UV

def wilsonBoundaryTransfer (L z : ℝ) : ℝ :=
  if L=0 then 1 else L⁻¹ * ∫ t in (0:ℝ)..L, exp (-z*t)

theorem wilson_boundary_transfer_formula {L z : ℝ} (hL : 0<L) (hz : 0<z) :
    wilsonBoundaryTransfer L z = (1-exp (-(L*z)))/(L*z) := by
  let F := fun t : ℝ => exp (-z*t)/(-z)
  have hd (t : ℝ) : HasDerivAt F (exp (-z*t)) t := by
    convert ((((hasDerivAt_id t).const_mul (-z)).exp).div_const (-z)) using 1
    dsimp; field_simp
  rw [wilsonBoundaryTransfer,if_neg hL.ne',intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((continuous_const.mul continuous_id |>.rexp).intervalIntegrable _ _)]
  simp only [F,mul_zero,exp_zero,show -z*L=-(L*z) by ring]
  field_simp
  ring

theorem wilson_boundary_transfer_range {L z : ℝ} (hL : 0≤L) (hz : 0≤z) :
    exp (-(L*z)) ≤ wilsonBoundaryTransfer L z ∧ wilsonBoundaryTransfer L z ≤ 1 := by
  rcases hL.eq_or_lt with h|h
  · subst L; simp [wilsonBoundaryTransfer]
  rw [wilsonBoundaryTransfer,if_neg h.ne']
  have hm : Continuous (fun t : ℝ => exp (-z*t)) := continuous_const.mul continuous_id |>.rexp
  have hInt (a : ℝ) : (∫ _ in (0:ℝ)..L, a) = L*a := by simp
  constructor
  · have hh := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => exp (-(L*z))) (g := fun t => exp (-z*t)) h.le
      intervalIntegrable_const (hm.intervalIntegrable _ _) (fun t ht => exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left ht.2 hz]))
    rw [hInt] at hh
    calc
      _ = L⁻¹*(L*exp (-(L*z))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr h.le)
  · have hh := intervalIntegral.integral_mono_on (μ := volume) (f := fun t => exp (-z*t)) (g := fun _ => 1) h.le
      (hm.intervalIntegrable _ _) intervalIntegrable_const (fun t ht =>
        exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht.1))
    rw [hInt,mul_one] at hh
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr h.le)).trans_eq (inv_mul_cancel₀ h.ne')

theorem wilson_boundary_transfer_tip {z : ℝ} (hz : 0≤z) :
    Tendsto (fun L => wilsonBoundaryTransfer L z) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hf : Continuous (fun L : ℝ => exp (-(L*z))) := (continuous_id.mul continuous_const).neg.rexp
  have ht : Tendsto (fun L : ℝ => exp (-(L*z))) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_mul,neg_zero,exp_zero] using (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ L in 𝓝[>] (0:ℝ), 0<L := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (hp.mono fun _ h => (wilson_boundary_transfer_range h.le hz).1)
    (hp.mono fun _ h => (wilson_boundary_transfer_range h.le hz).2)

/-- The original inverse-moment threshold also holds with two boundary
readouts at a fixed nonzero external mode. They use the same depth as
the n internal photon lines. -/
theorem wilson_source_boundary_one_visit_iff (μ : Measure ℝ) [IsFiniteMeasure μ] {u : ℝ → ℝ}
    (hu : Integrable u) (hu0 : ∀ h, 0≤u h) (hs : ∀ h, h∉Icc (1:ℝ) 2 → u h=0) (hM : 0<∫ h, u h)
    {n : ℕ} (hn : 0<n) {σ : ℝ} (hσ : |σ|=1) (j : Fin 4) {p : Fin 4 → ℤ} (hp : p j=0) :
    (∫⁻ L in Ici (0:ℝ), ENNReal.ofReal ((wilsonBoundaryTransfer L (‖wilsonIntegerMomentum p‖^2))^2) *
      wilsonOneVisitResponse (wilsonChargedLengthMeasure u) n L σ j p ∂μ) < ∞ ↔
      μ {0}=0 ∧ (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(-(n:ℝ)/2)) ∂μ) < ∞ := by
  let z := ‖wilsonIntegerMomentum p‖^2
  have hz : 0≤z := sq_nonneg _
  let R := fun L => wilsonOneVisitResponse (wilsonChargedLengthMeasure u) n L σ j p
  let U := fun L => ENNReal.ofReal ((wilsonBoundaryTransfer L z)^2)*R L
  let C := (exp (-z)^2)⁻¹
  have hC : 0<C := by dsimp [C]; positivity
  change (∫⁻ L in Ici (0:ℝ), U L ∂μ) < ∞ ↔ _
  have hupp (L : ℝ) (hL : 0≤L) : U L ≤ R L := by
    have ht := wilson_boundary_transfer_range hL hz
    apply mul_le_of_le_one_left'
    rw [←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    simpa only [one_pow] using pow_le_pow_left₀ ((exp_pos _).le.trans ht.1) ht.2 2
  have hlow (L : ℝ) (hL : L∈Icc (0:ℝ) 1) : R L ≤ ENNReal.ofReal C*U L := by
    dsimp only [U]
    rw [←mul_assoc]
    apply le_mul_of_one_le_left'
    rw [←ENNReal.ofReal_mul hC.le,←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have ht : exp (-z) ≤ wilsonBoundaryTransfer L z := (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hL.2 hz])).trans
      (wilson_boundary_transfer_range hL.1 hz).1
    dsimp only [C]
    exact (inv_mul_cancel₀ (pow_ne_zero 2 (exp_pos (-z)).ne')).ge.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le ht 2) (by positivity))
  obtain ⟨hfin,_,_⟩ := wilson_charged_length_mass hu hu0 hs hM
  letI := hfin
  have hr := wilson_source_one_visit_iff μ hu hu0 hs hM hn hσ j hp
  constructor
  · intro h
    apply hr.mp
    have hsmall := lintegral_mono_ae (μ := μ.restrict (Icc (0:ℝ) 1))
      ((ae_restrict_mem measurableSet_Icc).mono hlow)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hsmall
    have hsfin := lt_of_le_of_lt hsmall (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((lintegral_mono_set Icc_subset_Ici_self).trans_lt h))
    let mass := wilsonChargedLengthMeasure u (Icc (1:ℝ) 2)
    let A := ENNReal.ofReal (312*(1+|wilsonAxisSum|))
    have hbig : ∫⁻ L in Ioi (1:ℝ), R L ∂μ ≤ ((4*8^n*mass)*A^n)*μ (Ioi 1) := by
      rw [←setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioi] with L hL
      apply (wilson_one_visit_bounds _ n L hσ j hp).2.trans
      apply mul_le_mul_left'
      apply pow_le_pow_left'
      apply (wilson_budget_sharp_bounds (lt_trans zero_lt_one hL)).1.trans (ENNReal.ofReal_le_ofReal _)
      exact div_le_self (by positivity) (one_le_sqrt.mpr hL.le)
    have htail : (∫⁻ L in Ioi (1:ℝ), R L ∂μ)<∞ := by
      apply hbig.trans_lt
      have hmass : mass<∞ := measure_lt_top _ _
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num)
        (ENNReal.pow_lt_top (by norm_num))) hmass) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) (measure_lt_top _ _)
    have hcover : Ici (0:ℝ) ⊆ Icc 0 1 ∪ Ioi 1 := by intro L hL; by_cases h₁ : L≤1; exact Or.inl ⟨hL,h₁⟩; exact Or.inr (lt_of_not_ge h₁)
    exact ((lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)).trans_lt (ENNReal.add_lt_top.mpr ⟨hsfin,htail⟩)
  · intro h
    exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ici).mono hupp)).trans_lt (hr.mpr h)

end UV
