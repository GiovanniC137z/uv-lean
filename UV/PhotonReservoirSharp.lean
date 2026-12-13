import UV.PhotonReservoirRings
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Sharp first-trace criterion for the matched reservoir, without a third moment. -/
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace UV.PhotonReservoir
open private measured from UV.PhotonReservoirRings

/-- Integrate the weighted kernel directly. This also covers an atom at s=0. -/
theorem log_slice {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) :
    IntegrableOn (fun x => defect b x s / x) (Ioi b) ∧
    (∫ x in Ioi b, ‖defect b x s / x‖) = (s-b)^2 * log (1+s/b) := by
  let f := fun x : ℝ => -(s-b)^2 * log (1+s/x)
  have hd : ∀ x ∈ Ici b, HasDerivAt f (defect b x s / x) x := by
    intro x hx
    have hp : 0 < x := hb.trans_le hx
    have hq : 0 < x+s := by positivity
    have h : 0 < 1+s/x := by positivity
    have d := ((hasDerivAt_const x s).div (hasDerivAt_id' x) hp.ne').const_add 1
    apply ((d.log h.ne').const_mul (-(s-b)^2)).congr_deriv
    simp only [Pi.div_apply, defect]
    rw [show 1+s/x=(x+s)/x by field_simp]
    field_simp
    ring
  have hn : ∀ x ∈ Ioi b, 0 ≤ defect b x s / x := by
    intro x hx
    have hp : 0 < x := hb.trans hx
    unfold defect
    positivity
  have hl : Tendsto f atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => 1+s/x) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using
        ((show Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero).const_mul s).const_add (1:ℝ)
    simpa [f, Function.comp_def] using ((Real.continuousAt_log one_ne_zero).tendsto.comp ht).const_mul (-(s-b)^2)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hl,?_⟩
  have eq : (∫ x in Ioi b, ‖defect b x s / x‖) = ∫ x in Ioi b, defect b x s / x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact (Real.norm_eq_abs _).trans (abs_of_nonneg (hn x hx))
  rw [eq,integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl]
  simp [f]

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

def traceEnvelope (μ : Measure ℝ) (x : ℝ) :=
  ∫ s, ‖defect (node μ) x s / x‖ ∂μ

theorem envelope_iff (D : PairData μ) :
    IntegrableOn (traceEnvelope μ) (Ioi (node μ)) ↔
    Integrable (fun s => (s-node μ)^2 * log (1+s/node μ)) μ := by
  let b := node μ
  let ν := (volume : Measure ℝ).restrict (Ioi b)
  let F := fun z : ℝ × ℝ => defect b z.1 z.2 / z.1
  have hf : Measurable F := by unfold F defect; fun_prop
  have hm : AEStronglyMeasurable F (ν.prod μ) := hf.aestronglyMeasurable
  have hx : ∀ᵐ x ∂ν, Integrable (fun s => F (x,s)) μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h
    exact (defect_integrable D ((node_pos D).trans h) b).div_const x
  have hs : ∀ᵐ s ∂μ, Integrable (fun x => F (x,s)) ν :=
    D.support_nonneg.mono fun _ h => (log_slice (node_pos D) h).1
  have eq : (fun s => ∫ x, ‖F (x,s)‖ ∂ν) =ᵐ[μ] fun s => (s-b)^2 * log (1+s/b) :=
    D.support_nonneg.mono fun _ h => (log_slice (node_pos D) h).2
  exact ((integrable_prod_iff hm).trans (and_iff_right hx)).symm.trans
    (((integrable_prod_iff' hm).trans (and_iff_right hs)).trans (integrable_congr eq))

theorem envelope_bounds (D : PairData μ) {x : ℝ} (hx : node μ < x) :
    x * |relative μ x| ≤ traceEnvelope μ x ∧
    traceEnvelope μ x ≤ (4*(1+mass μ)) * (x * |relative μ x|) := by
  obtain ⟨bp,cp,zp,_⟩ := unique_reservoir D
  have xp := bp.trans hx
  have hxp := add_pos xp bp
  have lo := (photon_spectrum D (g:=0) ⟨le_rfl,zero_le_one⟩ xp).2.1
  have hi : photon μ 0 x ≤ (1+mass μ)/x := by
    have h := div_le_div_of_nonneg_left cp.le xp (le_add_of_nonneg_right bp.le)
    simp only [photon,sub_zero,one_mul,zero_mul,add_zero,neutral]
    calc x⁻¹+(light μ/x+heavy μ/(x+node μ)) ≤ x⁻¹+(light μ/x+heavy μ/x) := by linarith
         _ = _ := by dsimp [light]; ring
  have mp : 0 ≤ 1+mass μ := by
    have h : 0≤mass μ := integral_nonneg (fun _ => zero_le_one)
    linarith
  obtain ⟨remn,sgn⟩ := exact_remainder D xp
  have id : traceEnvelope μ x = photon μ 0 x * |relative μ x| * (x+node μ)^2 := by
    have eq : (fun s => ‖defect (node μ) x s / x‖) =ᵐ[μ] fun s => defect (node μ) x s / x := by
      filter_upwards [D.support_nonneg] with s hs
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold defect; positivity)]
    rw [traceEnvelope,integral_congr_ae eq,integral_div,abs_of_nonpos sgn,mul_neg,remn]
    field_simp
  rw [id]
  constructor
  · calc
      x * |relative μ x| = x⁻¹ * |relative μ x| * x^2 := by field_simp
      _ ≤ photon μ 0 x * |relative μ x| * (x+node μ)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right lo (abs_nonneg _))
          (pow_le_pow_left₀ xp.le (le_add_of_nonneg_right bp.le) 2)
          (sq_nonneg _) (mul_nonneg ((inv_pos.mpr xp).le.trans lo) (abs_nonneg _))
  · calc
      _ ≤ (1+mass μ)/x * |relative μ x| * (2*x)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
          (pow_le_pow_left₀ hxp.le (by linarith : x+node μ ≤ 2*x) 2)
          (sq_nonneg _) (by positivity)
      _ = _ := by field_simp <;> ring

/-- Display 818. The full absolute first trace has exactly the logarithmic
moment threshold, including the low momentum part of the integral. -/
theorem first_trace_iff (D : PairData μ) :
    IntegrableOn (fun x => x * |relative μ x|) (Ioi 0) ↔
    Integrable (fun s => (s-node μ)^2 * log (1+s/node μ)) μ := by
  rw [← envelope_iff D]
  have bp := node_pos D
  have mf : Measurable (fun x => x * |relative μ x|) :=
    measurable_id.mul (continuous_abs.measurable.comp (measured μ))
  constructor
  · intro h
    have m : Measurable (fun z : ℝ × ℝ => ‖defect (node μ) z.1 z.2 / z.1‖) := by
      unfold defect
      fun_prop
    have me : Measurable (traceEnvelope μ) := m.stronglyMeasurable.integral_prod_right'.measurable
    have ht := h.mono_set (Ioi_subset_Ioi bp.le)
    refine Integrable.mono' (ht.const_mul (4*(1+mass μ))) me.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hn : 0 ≤ traceEnvelope μ x := integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact (envelope_bounds D hx).2
  · intro h
    have tail : IntegrableOn (fun x => x * |relative μ x|) (Ioi (node μ)) := by
      refine Integrable.mono' h mf.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have xp : 0 < x := bp.trans hx
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg xp.le (abs_nonneg _))]
      exact (envelope_bounds D hx).1
    have small : IntegrableOn (fun x => x * |relative μ x|) (Ioc 0 (node μ)) := by
      have hc := integrableOn_const (μ:=(volume : Measure ℝ)) (s:=Ioc (0:ℝ) (node μ))
        (C:=node μ) measure_Ioc_lt_top.ne (by simp)
      refine Integrable.mono' hc mf.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have xp : 0 < x := hx.1
      have mp : 0 < 1+mass μ := by
        have hm : 0≤mass μ := integral_nonneg (fun _ => zero_le_one)
        linarith
      have hr := (transfer_ratio D (g:=1) ⟨zero_le_one,le_rfl⟩ xp).2
      have hs := (exact_remainder D xp).2
      have bound : |relative μ x| ≤ 1 := by
        rw [abs_of_nonpos hs]
        linarith [(inv_pos.mpr mp)]
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg xp.le (abs_nonneg _))]
      exact (mul_le_of_le_one_right xp.le bound).trans hx.2
    apply (small.union tail).mono_set
    intro x hx
    exact (le_or_gt x (node μ)).imp (fun h => ⟨hx,h⟩) (fun h => h)

end UV.PhotonReservoir
