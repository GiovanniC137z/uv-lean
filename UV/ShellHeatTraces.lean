import UV.ShellHeatPolar
import UV.RadialSingletPlane

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Real RadialSinglet ShellTailTest
open scoped RealInnerProductSpace

variable (K : Neumann 248)

theorem all_cont {t : ℝ} (ht : 0 < t) : Continuous (allStates K t) :=
  continuous_const.mul ((K.spatial ht).comp (by unfold north; fun_prop :
    Continuous (fun r => (north r,north r))))

theorem all_diagonal : DiagonalBounds (allStates K) (fun t _ => (t ^ 124)⁻¹) := by
  have hv := vol_pos 248
  have hm : 0 < massG 248 := by unfold massG; positivity
  obtain ⟨C,hC,hb⟩ := K.gaussian_upper (by decide)
  refine ⟨vol 248*(massG 248)⁻¹,vol 248*C,by positivity,by positivity,?_⟩
  intro t ht
  refine ⟨(all_cont K ht.1).aestronglyMeasurable,?_⟩
  intro r hr
  have hl := K.free_lower (axis_ball hr) (axis_ball hr) ht.1
  have hu := hb t ht _ (axis_ball hr) _ (axis_ball hr)
  simp only [G,dimension_power ht.1,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,neg_zero,zero_div,exp_zero,mul_one] at hl hu
  rw [allStates,mul_assoc,mul_assoc (vol 248) C]
  refine ⟨mul_le_mul_of_nonneg_left ?_ hv.le,mul_le_mul_of_nonneg_left hu hv.le⟩
  rwa [inv_mul_eq_div,div_le_iff₀ hm]

theorem all_cost : HeatOrder (radialTrace (allStates K)) 124 1 :=
  full_angular_heat_order (all_diagonal K)

theorem late : ∃ C : ℝ, ∀ t ∈ Ici (1:ℝ), ∀ r ∈ Ioc (0:ℝ) 1,
    allStates K t r ≤ C ∧ singlet K t r ≤ C := by
  obtain ⟨D,hD,b⟩ := K.upper (by decide)
  let C := vol 248*(D*2)
  have ha := angle_pos
  have hv := vol_pos 248
  refine ⟨C,?_⟩
  intro t ht r hr
  have ht' := zero_lt_one.trans_le (mem_Ici.mp ht)
  have hp (z) (hz : z ∈ B 248) : K.p t (north r) z ≤ D*2 := by
    apply (b t ht' _ (axis_ball hr) z hz).trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    linarith [Real.rpow_le_one_of_one_le_of_nonpos (mem_Ici.mp ht) (neg_nonpos.mpr (N_nonneg 248))]
  refine ⟨mul_le_mul_of_nonneg_left (hp _ (axis_ball hr)) hv.le,?_⟩
  have he : C = ∫ θ in (0:ℝ)..π, sin θ ^ 246 * (vol 248/angleMass*(D*2)) := by
    rw [intervalIntegral.integral_mul_const]
    change C = angleMass*_
    unfold C
    field_simp
  rw [he,singlet,polarAverage]
  have hc : Continuous (meridian K t r) :=
    (meridian_cont K ht').comp (continuous_const.prodMk continuous_id)
  apply intervalIntegral.integral_mono_on pi_pos.le
    (((continuous_sin.pow 246).mul hc).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  exact fun θ hθ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hp _ (turn_ball hr θ)) (by positivity : 0 ≤ vol 248/angleMass))
    (pow_nonneg (sin_nonneg_of_mem_Icc hθ) _)

theorem late_trace {f : ℝ → ℝ → ℝ} (hc : ∀ t > 0, Continuous (f t))
    (h : ∃ C : ℝ, ∀ t ∈ Ici (1:ℝ), ∀ r ∈ Ioc (0:ℝ) 1, f t r ≤ C) :
    ∃ M : ℝ, ∀ t ∈ Ici 1, radialTrace f t ≤ M := by
  obtain ⟨C,hC⟩ := h
  refine ⟨∫ r in Ioc (0:ℝ) 1, contactDensity r*C,?_⟩
  intro t ht
  have hw : Continuous contactDensity := by unfold contactDensity; fun_prop
  rw [radialTrace,intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_mono_on ((hw.mul (hc _ (zero_lt_one.trans_le (mem_Ici.mp ht)))).intervalIntegrable 0 1).1
    ((hw.mul continuous_const).intervalIntegrable 0 1).1 measurableSet_Ioc ?_
  exact fun r hr => mul_le_mul_of_nonneg_left (hC _ ht _ hr)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 248) (pow_nonneg hr.1.le 243))

open SectorPlane
theorem locked_thresholds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (diamond : Plane E)
    (X₀ : ℝ) (x : Spatial) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (fullGammaTraceMass (fun t => lockedTorusDiagonal diamond X₀ x c t *
        radialTrace (singlet K) t) d < ⊤ ↔ 4 < d) ∧
    (fullGammaTraceMass (fun t => lockedTorusDiagonal diamond X₀ x c t *
        radialTrace (allStates K) t) d < ⊤ ↔ 126 < d) := by
  obtain ⟨C,hC⟩ := late K
  exact locked_full_thresholds diamond X₀ x hc hd (singlet_diagonal K) (all_diagonal K)
    (late_trace (fun _ ht => singlet_cont K ht) ⟨C,fun t ht r hr => (hC t ht r hr).2⟩)
    (late_trace (fun _ ht => all_cont K ht) ⟨C,fun t ht r hr => (hC t ht r hr).1⟩)

end UV.ShellHeat
