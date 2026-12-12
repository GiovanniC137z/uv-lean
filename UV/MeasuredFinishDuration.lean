import UV.ExponentialNaturalMoments
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The independent uniform squared radii, the time of the last
record and the resulting spectral heat integral. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real Filter
open scoped ENNReal

def heatWeight (a : ℝ) (p : ℕ) (t : ℝ) := min ((t/a)^p) 1

def shellUniform := (volume : Measure ℝ).restrict (Icc 0 1)

instance : IsProbabilityMeasure shellUniform := ⟨by simp [shellUniform]⟩

variable {J : Type*} [Fintype J] [Nonempty J]

def lastArrival (a : ℝ) (w : J→ℝ) := a * Finset.univ.sup' Finset.univ_nonempty (fun j => √(w j))

theorem last_arrival_cdf {a t : ℝ} (ha : 0<a) (ht : 0≤t) :
    (Measure.pi (fun _ : J => shellUniform)).real {w | lastArrival a w ≤ t} =
      heatWeight a (2*Fintype.card J) t := by
  have eq : {w : J→ℝ | lastArrival a w ≤ t} =
      univ.pi (fun _ => Iic ((t/a)^2)) := by
    ext w
    simp only [Set.mem_setOf_eq,lastArrival,←le_div_iff₀' ha,Finset.sup'_le_iff,Finset.mem_univ,
      Set.mem_pi,Set.mem_univ,forall_true_left,mem_Iic,Real.sqrt_le_iff]
    simp [show 0≤t/a by positivity]
  rw [eq,Measure.real,Measure.pi_pi]
  have hz : shellUniform (Iic ((t/a)^2)) = ENNReal.ofReal (min ((t/a)^2) 1) := by
    rw [shellUniform,Measure.restrict_apply measurableSet_Iic,
      show Iic ((t/a)^2) ∩ Icc 0 1 = Icc 0 (min ((t/a)^2) 1) by
        ext x; simp [and_left_comm],Real.volume_Icc,sub_zero]
  rw [Finset.prod_const,Finset.card_univ,hz,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)]
  unfold heatWeight
  rw [pow_mul]
  by_cases h : (t/a)^2≤1
  · rw [min_eq_left h,min_eq_left (pow_le_one₀ (sq_nonneg _) h)]
  · rw [min_eq_right (not_le.mp h).le,one_pow,min_eq_right (one_le_pow₀ (not_le.mp h).le)]

variable {a z : ℝ} {p : ℕ}

theorem heat_weight_bounds (ha : 0<a) (hp : 0<p) {t : ℝ} (ht : 0<t) :
    0≤heatWeight a p t ∧ heatWeight a p t ≤ 1 ∧ heatWeight a p t ≤ t/a := by
  refine ⟨by unfold heatWeight; positivity,min_le_right _ _,?_⟩
  by_cases h : t/a≤1
  · exact (min_le_left _ _).trans (pow_le_of_le_one (by positivity) h hp.ne')
  · exact (min_le_right _ _).trans (not_le.mp h).le

theorem heat_weight_integrable (ha : 0<a) (hp : 0<p) (hz : 0<z) :
    IntegrableOn (fun t => heatWeight a p t * exp (-(t*z))/t) (Ioi 0) := by
  apply ((exponential_natural_moment_integrable 0 hz).div_const a).mono'
    (by unfold heatWeight; exact (by fun_prop : Measurable _).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0<t at ht
  obtain ⟨hw,_,h⟩ := heat_weight_bounds ha hp ht
  simp only [norm_eq_abs,abs_of_nonneg (by positivity : 0≤heatWeight a p t * exp (-(t*z))/t),
    pow_zero,one_mul,neg_mul,mul_comm z t]
  calc
    _ ≤ (t/a) * exp (-(t*z))/t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (exp_pos _).le) ht.le
    _ = _ := by field_simp

def eOne (w : ℝ) := ∫ v in Ioi (1:ℝ), exp (-(w*v))/v

theorem spectral_heat_record {τ : ℝ} (hτ : 0<τ) (z : ℝ) :
    (∫ t in Ioi τ, exp (-(t*z))/t) = eOne (τ*z) := by
  let f := fun t : ℝ => exp (-(t*z))/t
  have eq : (fun v => exp (-(τ*z*v))/v) = fun v => τ*f (τ*v) := by
    funext v
    unfold f
    rw [mul_right_comm τ z v]
    field_simp
  rw [eOne,eq,integral_const_mul,integral_comp_mul_left_Ioi f 1 hτ,
    smul_eq_mul,mul_one,←mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul]

/-- The planar diagonal heat kernel, integrated from the recorded
duration and then averaged. The factor 2π is kept outside. -/
theorem heat_normal_record {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τ : Ω→ℝ} (hm : Measurable τ) (hτ : ∀ᵐ w ∂μ, 0<τ w)
    (ha : 0<a) (hp : 0<p) (hz : 0<z)
    (hcdf : ∀ t, 0<t → μ.real {w | τ w ≤ t} = heatWeight a p t) :
    let Φ := 2*π*(∫ w, (∫ t in Ioi (τ w), exp (-(t*z))/(4*π*t)) ∂μ)
    2*Φ = (∫ t in Ioi (0:ℝ), heatWeight a p t * exp (-(t*z))/t) ∧
      2*Φ = ∫ w, eOne (τ w*z) ∂μ := by
  intro Φ
  let f := fun t : ℝ => exp (-(t*z))/t
  let F := fun t w => (Set.indicator {w | τ w ≤ t} (fun _ => f t)) w
  have hF : Measurable (Function.uncurry F) := by
    have he : Function.uncurry F =
        Set.indicator {x : ℝ × Ω | τ x.2 ≤ x.1} (fun x => f x.1) := by
      ext x; simp only [F,Function.uncurry,Set.indicator,Set.mem_setOf_eq]
    rw [he]
    exact (by unfold f; fun_prop : Measurable _).indicator
      (measurableSet_le (hm.comp measurable_snd) measurable_fst)
  have obs (t : ℝ) (ht : 0<t) :
      (∫ w, F t w ∂μ) = heatWeight a p t * exp (-(t*z))/t := by
    unfold F
    rw [integral_indicator (measurableSet_le hm measurable_const),setIntegral_const,
      hcdf _ ht,smul_eq_mul]
    unfold f; ring
  have obs' (w) (hw : 0<τ w) :
      (∫ t in Ioi 0, F t w) = eOne (τ w*z) := by
    have he : (fun t => F t w) = (Ici (τ w)).indicator f := by
      funext t; simp [F,Set.indicator]
    rw [he,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_self_of_subset_left (Ici_subset_Ioi.mpr hw),integral_Ici_eq_integral_Ioi]
    exact spectral_heat_record hw z
  have integ : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod μ) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun t =>
        (integrable_const (f t)).indicator (measurableSet_le hm measurable_const)
    · apply (heat_weight_integrable ha hp hz).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [←obs t ht]
      apply integral_congr_ae
      filter_upwards with w
      change F t w = ‖F t w‖
      have hpos : 0<t := ht
      rw [norm_eq_abs,abs_of_nonneg]
      unfold F f; exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have exchange : (∫ t in Ioi (0:ℝ), heatWeight a p t * exp (-(t*z))/t) =
      ∫ w, eOne (τ w*z) ∂μ := by
    calc
      _ = ∫ t in Ioi (0:ℝ), ∫ w, F t w ∂μ := by
        exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (obs t ht).symm
      _ = _ := by
        rw [integral_integral_swap integ]
        exact integral_congr_ae (hτ.mono obs')
  suffices e : 2*Φ = ∫ w, eOne (τ w*z) ∂μ from ⟨e.trans exchange.symm,e⟩
  unfold Φ
  rw [←mul_assoc,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hτ] with w hw
  rw [←spectral_heat_record hw z,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  field_simp; ring

theorem independent_shell_heat (J : Type*) [Fintype J] [Nonempty J] (ha : 0<a) (hz : 0<z) :
    let μ := Measure.pi (fun _ : J => shellUniform)
    let τ := lastArrival (J:=J) a
    let Φ := 2*π*(∫ w, (∫ t in Ioi (τ w), exp (-(t*z))/(4*π*t)) ∂μ)
    2*Φ = (∫ t in Ioi (0:ℝ), heatWeight a (2*Fintype.card J) t * exp (-(t*z))/t) ∧
      2*Φ = ∫ w, eOne (τ w*z) ∂μ := by
  intro μ τ
  have hm : Measurable τ := by
    unfold τ lastArrival
    exact measurable_const.mul (Continuous.finset_sup'_apply (f:=fun j (w : J→ℝ) => √(w j))
      Finset.univ_nonempty (fun j _ => by fun_prop)).measurable
  have hp : 0<2*Fintype.card J := Nat.mul_pos (by decide) Fintype.card_pos
  have hz0 : μ.real {w | τ w ≤ 0} = 0 := by
    rw [last_arrival_cdf ha le_rfl]
    simp [heatWeight,hp.ne']
  have ht : ∀ᵐ w ∂μ, 0<τ w := by
    rw [ae_iff]
    simp only [not_lt]
    rwa [measureReal_eq_zero_iff] at hz0
  exact heat_normal_record hm ht ha hp hz (fun t h => last_arrival_cdf ha h.le)

end UV.MeasuredFinish
