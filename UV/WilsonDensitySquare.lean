import UV.ChordSoftSquare

noncomputable section
namespace UV.RelativeSoft
open UV.SectorPlane MeasureTheory Set Real
local instance wilsonDensityMeasurable : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance wilsonDensityBorel : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩
open private radial_eval from UV.ChordSoftSquare

theorem cap_radial (n : ℕ) (hn : n ≠ 0) :
    IntegrableOn (fun y : ℝ => y*(max 0 (1-y))^n) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), y*(max 0 (1-y))^n) = 1/((n+1:ℝ)*(n+2)) := by
  let f := fun y : ℝ => y^n-y^(n+1)
  let g := fun y : ℝ => f (1-y)
  have he : (fun y : ℝ => y*(max 0 (1-y))^n) = (Iic (1:ℝ)).indicator g := by
    ext y
    by_cases h : y ≤ 1
    · rw [indicator_of_mem (mem_Iic.mpr h),max_eq_right (sub_nonneg.mpr h)]
      unfold g f
      rw [pow_succ]
      ring
    · rw [indicator_of_notMem (mt mem_Iic.mp h),max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),
        zero_pow hn,mul_zero]
  have cg : Continuous g := by unfold g f; fun_prop
  rw [he,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic]
  constructor
  · rw [IntegrableOn,integrable_indicator_iff measurableSet_Iic,IntegrableOn,Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic]
    exact cg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← intervalIntegral.integral_of_le zero_le_one]
  unfold g
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  unfold f
  rw [intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x^n) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x^(n+1)) by fun_prop).intervalIntegrable _ _),integral_pow,integral_pow]
  simp
  field_simp
  ring

def wilsonCap (L : ℝ) (k : EuclideanPlaneMomentum) := max 0 (1-‖k‖^2/L^2)

theorem cap_volume {L : ℝ} (hL : 0<L) (n : ℕ) (hn : n ≠ 0) :
    Integrable (fun k => wilsonCap L k ^ n) ∧
    (∫ k, wilsonCap L k ^ n) = π^2*L^4/((n+1:ℝ)*(n+2)) := by
  have h := radial_eval (inv_pos.mpr hL) (fun k => wilsonCap L k ^ n)
    (fun y => (max 0 (1-y))^n) _ (fun k _ => by
      simp only [wilsonCap,inv_pow,div_eq_mul_inv,mul_comm]) (fun _ => rfl) (cap_radial n hn).1
  refine ⟨h.1,h.2.trans ?_⟩
  rw [(cap_radial n hn).2,inv_pow,div_inv_eq_mul]
  ring

def wilsonDensity (L : ℝ) (k : EuclideanPlaneMomentum) :=
  (124*123)/(π^2*L^4)*wilsonCap L k^122

theorem wilson_density_mass {L : ℝ} (hL : 0<L) :
    (∫ k, wilsonDensity L k) = 1 := by
  unfold wilsonDensity
  rw [integral_const_mul,(cap_volume hL 122 (by decide)).2]
  norm_num
  field_simp

theorem wilson_density_square {L : ℝ} (hL : 0<L) :
    (∫ k, wilsonDensity L k ^ 2) = (124*123)^2/(π^2*245*246*L^4) := by
  simp only [wilsonDensity,mul_pow,← pow_mul]
  rw [integral_const_mul,(cap_volume hL (122*2) (by decide)).2]
  norm_num
  field_simp
  ring
end UV.RelativeSoft
