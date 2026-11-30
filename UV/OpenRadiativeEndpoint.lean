import UV.OpenRadiativeCut
import UV.ContinueNormalLegProfile

/-! The specified curvature contribution to the outgoing charged endpoint.
The multiplier is evaluated on the two-body invariant rather than the null
photon's own virtuality. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace UV.OpenRadiativeCut

/-- The fixed 248-ball evaluated on z=(E+r)²−m² along a genuine unit direction. -/
def endpointMark (m L : ℝ) (u : SectorPlane.UnitVector (WilsonBallSpace (Fin 248))) (r : ℝ) :=
  (normalShellCharacteristic ((L^2*((E m r+r)^2-m^2)) • u.val)).re

private theorem mark_continuous (m L : ℝ) (u : SectorPlane.UnitVector (WilsonBallSpace (Fin 248))) :
    Continuous (endpointMark m L u) := by
  unfold endpointMark
  apply Complex.continuous_re.comp
  apply normal_shell_characteristic_continuous.comp
  unfold E
  fun_prop

private theorem mark_le_one (m L : ℝ) (u : SectorPlane.UnitVector (WilsonBallSpace (Fin 248))) (r : ℝ) :
    |endpointMark m L u r| ≤ 1 := (Complex.abs_re_le_norm _).trans (normal_shell_characteristic_le_one _)

/-- The actual normalized ball supplies at least two inverse powers of radial
momentum. This estimate uses only part of its decay. -/
theorem endpoint_decay {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (u : SectorPlane.UnitVector (WilsonBallSpace (Fin 248))) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0<r → |endpointMark m L u r| ≤ C/r^2 := by
  obtain ⟨B,hB,bound⟩ := normal_shell_characteristic_decay (Fin 248) (by simp)
  let a := L^2*(2*m)
  have ha : 0<a := by dsimp [a]; positivity
  refine ⟨B/a^2, by positivity, ?_⟩
  intro r hr
  let z := (E m r+r)^2-m^2
  have hE : (E m r)^2=m^2+r^2 := sq_sqrt (by positivity)
  have ep : m ≤ E m r := by nlinarith [sqrt_nonneg (m^2+r^2),sq_nonneg r,show 0≤E m r from sqrt_nonneg _]
  have hz : 2*m*r ≤ z := by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_right ep hr.le, sq_nonneg r]
  have zpos : 0<z := (mul_pos (mul_pos zero_lt_two hm) hr).trans_le hz
  have q := (Complex.abs_re_le_norm _).trans (bound ((L^2*z) • u.val))
  rw [norm_smul,Real.norm_of_nonneg (mul_pos (sq_pos_of_pos hL) zpos).le,u.property,mul_one] at q
  apply q.trans
  have hs : a*r ≤ 1+L^2*z := by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg L)]
  calc
    _ ≤ B/(a*r)^2 := div_le_div_of_nonneg_left hB.le (by positivity)
      (pow_le_pow_left₀ (mul_pos ha hr).le hs 2)
    _ = _ := by rw [mul_pow]; ring

/-- Within the printed one-parameter endpoint family the complete radial
weight is integrable precisely at unit relative coefficient. -/
theorem repaired_cut_iff {m L e : ℝ} (hm : 0<m) (hL : 0<L) (he : e≠0)
    (u : SectorPlane.UnitVector (WilsonBallSpace (Fin 248))) (b : ℝ) :
    IntegrableOn (fun r => density e m r * (1-b+b*endpointMark m L u r)^2) (Ioi 0) ↔ b=1 := by
  let g := endpointMark m L u
  obtain ⟨C,hC,hbound⟩ := endpoint_decay hm hL u
  have hg := mark_continuous m L u
  have hmeas : Measurable (density e m) := by unfold density E; fun_prop
  have small : Tendsto g atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun r => norm_nonneg _)) _
      (g := fun r : ℝ => C/r^2) ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      exact hbound _ hr
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        (tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)) |>.const_mul C
  constructor
  · intro hi
    by_contra hne
    let a := (1-b)^2/2
    have ha : 0<a := by dsimp [a]; exact half_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))
    have lt : a < (1-b)^2 := by dsimp [a] at ha ⊢; linarith
    have lim : Tendsto (fun r => (1-b+b*g r)^2) atTop (𝓝 ((1-b)^2)) := by
      simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x := 1-b) |>.add (small.const_mul b)).pow 2
    obtain ⟨A,hA⟩ := eventually_atTop.1 (lim.eventually_const_lt lt)
    let R := max 1 A
    have hR : 0<R := zero_lt_one.trans_le (le_max_left ..)
    apply radiative_tail_not_integrable he hm hR
    apply ((hi.mono_set (Ioi_subset_Ioi hR.le)).const_mul a⁻¹).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi R) measurableSet_Ioi] with r hr
    have p := (infrared_bound e hm (hR.trans hr)).1
    rw [Real.norm_of_nonneg p]
    have h := mul_le_mul_of_nonneg_left (hA r ((le_max_right 1 A).trans hr.le)).le p
    change density e m r ≤ a⁻¹*(density e m r*(1-b+b*g r)^2)
    rw [←div_eq_inv_mul,(le_div_iff₀ ha)]
    exact h
  · rintro rfl
    simp only [sub_self,zero_add,one_mul]
    let c := e^2/(8*π^2*m^2)
    have hc : 0≤c := by dsimp [c]; positivity
    have meas := hmeas.mul (hg.measurable.pow_const 2)
    have near : IntegrableOn (fun r => density e m r * (g r)^2) (Ioc 0 1) := by
      apply (integrableOn_const (C := c) (by simp)).mono' meas.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with r hr
      have bound := infrared_bound e hm hr.1
      rw [Real.norm_of_nonneg (mul_nonneg bound.1 (sq_nonneg _))]
      apply (mul_le_of_le_one_right bound.1 _).trans (bound.2.trans (mul_le_of_le_one_right hc hr.2))
      rw [←sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (mark_le_one m L u r)
    have far : IntegrableOn (fun r => density e m r * (g r)^2) (Ioi 1) := by
      have hp := (integrableOn_Ioi_rpow_iff (show (0:ℝ)<1 by norm_num)).mpr (show (-3:ℝ)< -1 by norm_num)
      apply (hp.const_mul (c*C^2)).mono' meas.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with r hr
      have hpos : (0:ℝ)<r := zero_lt_one.trans hr
      have B := infrared_bound e hm hpos
      rw [Real.norm_of_nonneg (mul_nonneg B.1 (sq_nonneg _))]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hbound r hpos) 2
      rw [sq_abs] at h
      apply (mul_le_mul B.2 h (sq_nonneg _) (mul_nonneg hc hpos.le)).trans_eq
      change c*r*(C/r^2)^2=c*C^2*r^(-3:ℝ)
      rw [show (-3:ℝ) = -(3:ℕ) by norm_num, rpow_neg hpos.le,rpow_natCast]
      field_simp
    simpa only [Ioc_union_Ioi_eq_Ioi zero_le_one] using near.union far

end UV.OpenRadiativeCut
