import UV.OppositeRectangle
import UV.OppositeShell

/-! The two essential anisotropic scales. A constant lower mass contradicts absolute integrability even at equality. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.OppositeShifts

open UV.ExpandedNormalWord UV.MixedReturn
open UV.DurationCorner (box mem_box box_meas power power_meas Above Below)
open UV.AngularWord (allCharged contribution cube)
variable {P α β u v r d l k t p q : ℝ}

theorem mass_floor (ha : 0<α) (hb : 0<β) (hp : 0≤P)
    (hr : r∈Ioc (0:ℝ) (1/8)) {z : ℝ} (hz : r≤z) (hv : 0<v) (hv' : v≤z^2) :
    ENNReal.ofReal (c P/(α*β)*r^(5+8*α-P)*v^β/z^5) ≤
      ∫⁻ w in rect (r^8) v,score P α β w := by
  have hr0 := hr.1
  have hz0 := hr0.trans_le hz
  have hc := c_pos P
  calc
    _ = ENNReal.ofReal (c P*r^(5-P)/z^5) * ∫⁻ w in rect (r^8) v,power ![α,β] w := by
      rw [rect_mass ha hb (by positivity) hv,←ENNReal.ofReal_mul (by positivity),
        ←rpow_natCast_mul hr0.le,show 5+8*α-P=5-P+8*α by ring,rpow_add hr0]
      push_cast
      congr 1
      ring
    _ ≤ _ := by
      rw [←lintegral_const_mul _ (power_meas _)]
      apply setLIntegral_mono' (rect_meas _ _)
      intro w hw
      obtain ⟨h,g⟩ := mem_rect.mp hw
      exact mul_le_mul' (shell_price hp hr hz h ⟨g.1,g.2.trans_le hv'⟩) le_rfl

theorem weighted_endpoint (ha : 0<α) (hb : 0<β) (hp : 0≤P)
    (hd : 0<d) (hd1 : d≤1) (hf : (∫⁻ w in box 1 d,score P α β w)<⊤) :
    P<5+8*α := by
  by_contra! h
  have hc := c_pos P
  obtain ⟨r,hr,_,hh⟩ := thin_strip (score_meas _ _ _) hd hf
    (show 0<c P/(α*β)*d^β by positivity)
  have h1 : r≤1 := by linarith [hr.2]
  apply hh.not_ge
  apply le_trans _ (mass_floor ha hb hp hr h1 hd (by simpa using hd1))
  rw [one_pow,div_one]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 h1 (by linarith))) (by positivity)

theorem crossover (ha : 0<α) (hb : 0<β) (hp : 0≤P)
    (hd : 0<d) (hf : (∫⁻ w in box 1 d,score P α β w)<⊤) :
    P/2<4*α+β := by
  by_contra! h
  have hc := c_pos P
  obtain ⟨r,hr,hd',hh⟩ := thin_strip (score_meas _ _ _) hd hf
    (show 0<c P/(α*β) by positivity)
  have h1 : r≤1 := by linarith [hr.2]
  have hr0 := hr.1
  have hd2 : r^2≤d := (pow_le_of_le_one hr0.le h1 (by decide)).trans hd'
  apply hh.not_ge
  apply le_trans _ (lintegral_mono_set (rect_mono le_rfl hd2))
  apply le_trans _ (mass_floor ha hb hp hr le_rfl (by positivity) le_rfl)
  apply ENNReal.ofReal_le_ofReal
  rw [←rpow_natCast_mul hr0.le,mul_assoc,←rpow_add hr0,le_div_iff₀ (by positivity),
    ←rpow_natCast]
  push_cast
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hr0 h1 (by linarith))
    (by positivity)

end UV.OppositeShifts
