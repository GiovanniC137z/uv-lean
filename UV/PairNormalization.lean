import UV.MeasuredFinishPairBound

noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real DiracTransfer
open scoped ENNReal

def pairWeight (L m s : ℝ) :=
  ((1+2*m^2/s)/(12*π^2) * √(1-4*m^2/s) * (lightMark L m (-s))^2)/s

theorem pair_scale {L m : ℝ} (hm : 0<m) (hL : L*m=1) (t : ℝ) :
    pairWeight L m (m^2*t) = openPair t / (12*π^2*m^2) := by
  have e : -(m^2*t)*(1+ -(m^2*t)/(4*m^2)) = m^2*(t*(t/4-1)) := by field_simp; ring
  have a : 2*m^2/(m^2*t) = 2/t := by rw [mul_comm 2, mul_div_mul_left _ _ (by positivity)]
  have b : 4*m^2/(m^2*t) = 4/t := by rw [mul_comm 4, mul_div_mul_left _ _ (by positivity)]
  rw [pairWeight,lightMark,e,sqrt_mul (sq_nonneg m),sqrt_sq hm.le,←mul_assoc L,hL,one_mul,
    a,b,openPair]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem pair_integral_scale {L m : ℝ} (hm : 0<m) (hL : L*m=1) :
    IntegrableOn (pairWeight L m) (Ioi (4*m^2)) ∧
    (∫ s in Ioi (4*m^2), pairWeight L m s) = (∫ t in Ioi 4, openPair t)/(12*π^2) := by
  have h := integral_comp_mul_left_Ioi (pairWeight L m) 4 (sq_pos_of_pos hm)
  simp only [pair_scale hm hL,integral_div,smul_eq_mul] at h
  rw [mul_comm 4]
  constructor
  · apply (integrableOn_Ioi_comp_mul_left_iff _ _ (sq_pos_of_pos hm)).mp
    simp only [pair_scale hm hL]
    exact open_pair_integrable.div_const _
  · field_simp at h ⊢
    linarith

def pairLaw (L m : ℝ) :=
  (volume.restrict (Ioi (4*m^2))).withDensity fun s => ENNReal.ofReal (pairWeight L m s)

theorem normalized_pair {L m : ℝ} (hm : 0<m) (hL : L*m=1) :
    let k := ∫ s in Ioi (4*m^2), pairWeight L m s
    1.08 < 12*π^2*k ∧ 0<k ∧ pairLaw L m univ = ENNReal.ofReal k ∧
      IsProbabilityMeasure ((ENNReal.ofReal k)⁻¹ • pairLaw L m) := by
  intro k
  obtain ⟨hi,eq⟩ := pair_integral_scale hm hL
  have low : 1.08 < 12*π^2*k := by
    unfold k
    rw [eq,mul_div_cancel₀ _ (by positivity)]
    exact lt_of_eq_of_lt (by norm_num : (1.08:ℝ)=108/100) open_pair_certificate
  have hk : 0<k := pos_of_mul_pos_right (by linarith : 0 < 12*π^2*k) (by positivity)
  have total : pairLaw L m univ = ENNReal.ofReal k := by
    rw [pairLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs' : 0<s := lt_trans (by positivity : 0<4*m^2) hs
      unfold pairWeight
      positivity
  refine ⟨low,hk,total,⟨?_⟩⟩
  rw [Measure.smul_apply,smul_eq_mul,total,ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr hk).ne' ENNReal.ofReal_ne_top]
end UV.MeasuredFinish
