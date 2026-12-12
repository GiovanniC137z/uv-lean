import UV.SwitchedFinishDebt
/-! A direct estimate on the actual ground-state paths. Instead of
estimating a first exit density, integrate the pathwise alternative over
an entire short interval at the smaller endpoint. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

variable {T s t : ℝ}

def switchAction (s t : ℝ) (p : RadialHistory T) :=
  ∫ v in Ioc s t,(p.val v)⁻¹^8

theorem action_nn (s t : ℝ) (p : RadialHistory T) : 0≤switchAction s t p :=
  integral_nonneg fun _=>by positivity

theorem action_integrable (hs:0≤s) (ht:t≤T) (p:RadialHistory T) :
    IntegrableOn (fun v=>(p.val v)⁻¹^8) (Icc s t) := by
  apply ContinuousOn.integrableOn_Icc
  exact (p.val.continuous.continuousOn.inv₀ fun x hx=>(p.property _ ⟨hs.trans hx.1,hx.2.trans ht⟩).ne').pow _

theorem gapRatio (p:RadialHistory T) {b u v:ℝ} (hb:0<b) (cap:b≤1) (bu:p.val u=b)
    (hv:|v-u|≤b^5) (gap:2*b < p.val v) : b⁻¹ ≤ radialRatio u v p := by
  have h : 0 < |v-u| := abs_pos.mpr (sub_ne_zero.mpr (by rintro rfl;linarith))
  rw [radialRatio,bu,le_div_iff₀ h]
  apply (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hb.le)).trans
  rw [show b⁻¹*b^5=b^4 by field_simp]
  exact (pow_le_pow_of_le_one hb.le cap (show (2:ℕ)≤4 by decide)).trans
    (pow_le_pow_left₀ hb.le (by linarith) 2)

set_option maxHeartbeats 800000 in
theorem window_budget (p:RadialHistory T) {b u a c:ℝ} (hb:0<b) (cap:b≤1) (bu:p.val u=b)
    (hs:0≤s) (ht:t≤T) (sa:s≤a) (ct:c≤t) (len:c-a=b^5)
    (dist:∀ v∈Icc a c, |v-u|≤b^5) (n:ℕ)
    (integ:IntegrableOn (fun v=>radialRatio u v p^(n+5)) (Icc 0 T)) :
    b⁻¹^n ≤ (512*switchAction s t p)^n + 2*excursion (n+5) u p := by
  let A := switchAction s t p
  let D := excursion (n+5) u p
  have na := action_nn s t p
  have nd := excursion_nn (n+5) u p
  have sub : Icc a c ⊆ Icc s t := Icc_subset_Icc sa ct
  have sub' : Icc a c ⊆ Icc (0:ℝ) T := sub.trans (Icc_subset_Icc hs ht)
  have i := action_integrable hs ht p
  have i₁ := i.mono_set sub
  have i₂ := integ.mono_set sub'
  have h : (∫ _v in Icc a c,(1:ℝ)) ≤ ∫ v in Icc a c,
      256*b^8*(p.val v)⁻¹^8 + b^(n+5)*radialRatio u v p^(n+5) := by
    apply setIntegral_mono_on (integrable_const _) ((i₁.const_mul _).add (i₂.const_mul _)) measurableSet_Icc
    intro v hv
    dsimp only
    have hp := p.property v (sub' hv)
    have nn := radial_ratio_nonneg u v p
    rcases le_or_gt (p.val v) (2*b) with small|big
    · apply le_add_of_le_of_nonneg _ (by positivity)
      change 1 ≤ 256*b^8*(p.val v)⁻¹^8
      rw [←show (2*b)^8=256*b^8 by ring,←mul_pow]
      rw [←div_eq_mul_inv]
      exact one_le_pow₀ ((one_le_div hp).mpr small)
    · apply le_add_of_nonneg_of_le (by positivity)
      change 1 ≤ b^(n+5)*radialRatio u v p^(n+5)
      rw [←mul_pow]
      rw [mul_comm]
      exact one_le_pow₀ ((inv_le_iff_one_le_mul₀ hb).mp (gapRatio p hb cap bu (dist _ hv) big))
  rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Icc,len,max_eq_left (by positivity),
    integral_add (i₁.const_mul _) (i₂.const_mul _),integral_const_mul,integral_const_mul] at h
  have m : (∫ v in Icc a c,(p.val v)⁻¹^8) ≤ A := by
    unfold A switchAction
    rw [←integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set i (.of_forall fun _=>by dsimp;positivity) (.of_forall sub)
  have l : (∫ v in Icc a c,radialRatio u v p^(n+5)) ≤ D :=
    setIntegral_mono_set integ (.of_forall fun _=>pow_nonneg (radial_ratio_nonneg ..) _) (.of_forall sub')
  have bd : b^5 ≤ 256*b^8*A+b^(n+5)*D := h.trans
    (add_le_add (mul_le_mul_of_nonneg_left m (by positivity)) (mul_le_mul_of_nonneg_left l (by positivity)))
  change _ ≤ (512*A)^n+2*D
  by_cases large : b⁻¹ ≤ 512*A
  · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) large n) (by unfold D;positivity)
  have sm : 512*b^3*A ≤ 1 := by
    have d : 512*A*b<1 := by rw [←lt_div_iff₀ hb,one_div];exact lt_of_not_ge large
    nlinarith only [d,mul_le_mul_of_nonneg_right
      (show b^3≤b by simpa using (pow_le_pow_of_le_one hb.le cap (show (1:ℕ)≤3 by decide))) na]
  apply le_add_of_nonneg_of_le (by unfold A;positivity)
  rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos hb 5)
  rw [pow_add] at bd
  nlinarith only [bd,mul_le_mul_of_nonneg_left sm (pow_nonneg hb.le 5)]

end UV.ClosedReturn
