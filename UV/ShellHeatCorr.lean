import UV.ShellHeatPhase

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

def corr (t : ℝ) (k : V n) := (vol n)⁻¹ • ∫ x, orbit K t k x ∂μ n

theorem corr_meas : Measurable (Function.uncurry (corr K)) :=
  measurable_const.smul (orbit_meas K).stronglyMeasurable.integral_prod_right'.measurable

theorem corr_norm (ht : 0 < T) (k : V n) : ‖corr K T k‖ ≤ 1 := by
  have hv := vol_pos n
  rw [corr,norm_smul,Real.norm_of_nonneg (by positivity)]
  have h := norm_integral_le_of_norm_le_const
    ((aeB n).mono fun x hx => orbit_norm K hx ht k)
  rw [mass_vol,one_mul] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (vol n)⁻¹)).trans_eq (inv_mul_cancel₀ hv.ne')

theorem ae_interior (n : ℕ) : ∀ᵐ z ∂μ n, ‖z‖ < 1 := by
  have ho : ∀ᵐ z ∂(volume : Measure (V n)), z ∉ sphere (0:V n) 1 := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_mem_eq] using Measure.addHaar_sphere_of_ne_zero volume (0:V n) one_ne_zero
  filter_upwards [aeB n,ae_restrict_of_ae (s:=B n) ho] with z hz h
  exact lt_of_le_of_ne (memB.mp hz) (fun he => h (mem_sphere_zero_iff_norm.mpr he))

variable {L r : ℝ} (A : V 4 →ₗᵢ[ℝ] V n)
open Bornology

theorem large_Q : ∀ᶠ Q in cobounded (V 4), 0 < ‖Q‖ :=
  tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)

theorem small_time (hL : 0 < L) (hr : 0 < r) :
    Tendsto (fun Q : V 4 => r/(L^2*‖Q‖^2)) (cobounded (V 4)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
    (Tendsto.const_mul_atTop (by positivity) ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_norm_cobounded_atTop)),?_⟩
  filter_upwards [large_Q] with Q h
  exact mem_Ioi.mpr (by positivity)

theorem orbit_limit (hx : ‖x‖ < 1) (hL : 0 < L) (hr : 0 < r) :
    Tendsto (fun Q : V 4 => orbit K (r/(L^2*‖Q‖^2)) (L • A Q) x)
      (cobounded (V 4)) (𝓝 (exp (-r):ℂ)) := by
  have hu := (tendsto_const_nhds (x:=(2:ℝ))).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub ((retained_limit hx).comp (small_time hL hr)))
  rw [sub_self,mul_zero] at hu
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [large_Q] with Q hQ
  have he := orbit_error K (memB.mpr hx.le)
    (by positivity : 0 < r/(L^2*‖Q‖^2)) (L • A Q)
  rw [norm_smul,Real.norm_of_nonneg hL.le,A.norm_map,
    show -(r/(L^2*‖Q‖^2))*(L*‖Q‖)^2 = -r by field_simp] at he
  exact he

theorem countable_Q : (cobounded (V 4)).IsCountablyGenerated := by
  rw [← comap_norm_atTop]
  infer_instance

theorem corr_limit (hL : 0 < L) (hr : 0 < r) :
    Tendsto (fun Q : V 4 => corr K (r/(L^2*‖Q‖^2)) (L • A Q))
      (cobounded (V 4)) (𝓝 (exp (-r):ℂ)) := by
  letI := countable_Q
  have hi : Tendsto (fun Q : V 4 =>
      ∫ x, orbit K (r/(L^2*‖Q‖^2)) (L • A Q) x ∂μ n)
        (cobounded (V 4)) (𝓝 (∫ _ : V n, (exp (-r):ℂ) ∂μ n)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) ((ae_interior n).mono fun x hx => orbit_limit K A hx hL hr)
    · filter_upwards with Q
      exact ((orbit_meas K).comp ((measurable_const (a:=(r/(L^2*‖Q‖^2),L • A Q))).prodMk measurable_id)).aestronglyMeasurable
    filter_upwards [large_Q] with Q hQ
    exact (aeB n).mono fun x hx => orbit_norm K hx (by positivity) _
  have hl := hi.const_smul (vol n)⁻¹
  rw [integral_const,mass_vol,smul_smul,inv_mul_cancel₀ (vol_pos n).ne',one_smul] at hl
  exact hl

end UV.ShellHeat
