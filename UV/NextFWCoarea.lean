import UV.NextFWPhase
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Order.IntermediateValue
/-! Pushforward forms of the two elastic Jacobians, tested against
arbitrary nonnegative functions, including unbounded ones. -/
noncomputable section
namespace UV.SectorPlane.Elastic
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

def pStar (m M E : ℝ) := sqrt (kallen (E^2) (m^2) (M^2)) / (2*E)

theorem shell_image (m M:ℝ) : total m M '' Ioi 0 = Ioi (|m|+|M|) := by
  have c : Continuous (total m M) := by unfold total energy;fun_prop
  have e : total m M 0 = |m|+|M| := by simp [total, energy,sqrt_sq_eq_abs]
  have lim : Tendsto (total m M) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro x
    have a : x ≤ energy m x :=
      (le_abs_self x).trans ((sqrt_sq_eq_abs x).symm.le.trans
        (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg m))))
    exact a.trans (le_add_of_nonneg_right (sqrt_nonneg _))
  rw [←e]
  refine Subset.antisymm ?_ (isPreconnected_Ioi.intermediate_value_Ioi
    (show (𝓝[>] (0:ℝ)) ≤ 𝓟 (Ioi 0) from inf_le_right)
    (show (atTop:Filter ℝ) ≤ 𝓟 (Ioi 0) from le_principal_iff.mpr (eventually_gt_atTop 0))
    c.continuousOn ((c.tendsto 0).mono_left nhdsWithin_le_nhds) lim)
  rintro _ ⟨p,hp,rfl⟩
  exact total_strict m M (mem_Ici.mpr le_rfl) (Ioi_subset_Ici_self hp) hp

theorem radial_pushforward (m M:ℝ) (F:ℝ→ℝ≥0∞) :
    (∫⁻ p in Ioi (0:ℝ), ENNReal.ofReal (((2*π)^4*p^2)/
        (((2*π)^3*2*energy m p)*((2*π)^3*2*energy M p))) * F (total m M p)) =
    ∫⁻ E in Ioi (|m|+|M|), ENNReal.ofReal (pStar m M E/(16*π^2*E))*F E := by
  have der (p:ℝ) (hp:p∈Ioi 0) : HasDerivAt (total m M)
      (p/energy m p+p/energy M p) p :=
    (energy_derivative m hp).add (energy_derivative M hp)
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun p hp=> (der p hp).hasDerivWithinAt)
    ((total_strict m M).injOn.mono Ioi_subset_Ici_self)
    (fun E => ENNReal.ofReal (pStar m M E/(16*π^2*E))*F E)
  rw [shell_image] at h
  rw [h]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro p hp
  have hp' : 0<p := hp
  have a : 0<total m M p := by unfold total energy; positivity
  have b : 0<p/energy m p+p/energy M p := by unfold energy;positivity
  obtain ⟨_,x,y,_⟩ := phase_space m M hp' 0 0
  rw [sqrt_sq a.le] at x y
  dsimp only [pStar]
  rw [←x,←y,←mul_assoc (ENNReal.ofReal _),←ENNReal.ofReal_mul (abs_nonneg _),phaseDensity,(der p hp).deriv,
    mul_div_cancel₀ _ (abs_pos.mpr b.ne').ne']

theorem transfer_pushforward (m M:ℝ) {p:ℝ} (hp:0<p) (w:ℝ→ℝ) :
    (∫⁻ c in Ioo (-1:ℝ) 1, ENNReal.ofReal
      (w (transfer p c)/flux m M p*phaseDensity m M p*(2*π))) =
    ∫⁻ t in Ioo (-4*p^2) 0, ENNReal.ofReal
      (w t/(16*π*kallen (total m M p ^2) (m^2) (M^2))) := by
  have d (c:ℝ) : HasDerivAt (transfer p) (2*p^2) c := by
    convert (((hasDerivAt_id' c).const_sub 1).const_mul (-2*p^2)) using 1
    ring
  have pos : 0<2*p^2 := by positivity
  have inj : InjOn (transfer p) (Ioo (-1:ℝ) 1) := by
    intro x _ y _ e
    have eq : 1-x=1-y := mul_left_cancel₀ (show -2*p^2≠0 by positivity) e
    linarith
  have image : transfer p '' Ioo (-1:ℝ) 1=Ioo (-4*p^2) 0 := by
    ext t
    constructor
    · rintro ⟨c,⟨a,b⟩,rfl⟩
      rw [mem_Ioo,transfer]
      constructor <;> nlinarith [mul_lt_mul_of_pos_left a pos,mul_lt_mul_of_pos_left b pos]
    · rintro ⟨a,b⟩
      refine ⟨1+t/(2*p^2),?_,?_⟩
      · rw [mem_Ioo]
        constructor
        · linarith [(lt_div_iff₀ pos).mpr (show (-2:ℝ)*(2*p^2)<t by linarith)]
        · linarith [div_neg_of_neg_of_pos b pos]
      · unfold transfer;field_simp;ring
  rw [←image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun c _=>(d c).hasDerivWithinAt) inj]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro c _
  dsimp only
  rw [←(phase_space m M hp c (w (transfer p c))).2.2.2,(d c).deriv,
    ←ENNReal.ofReal_mul (abs_nonneg _),mul_div_cancel₀ _ (abs_pos.mpr pos.ne').ne']

end UV.SectorPlane.Elastic
