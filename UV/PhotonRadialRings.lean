import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

/-! Absolute four-dimensional radial ring integrals from a bounded soft
multiplier and an inverse-cubic squared-momentum tail. -/
noncomputable section
open Set Filter Real MeasureTheory
namespace UV.PhotonRings

set_option maxHeartbeats 600000 in
theorem integrable_rings {f : ℝ→ℝ} (hf : Measurable f) {S B : ℝ}
    (soft : ∀ x∈Ioc (0:ℝ) 1, |f x|≤S) (hard : ∀ x>1, |f x|≤B/x^3)
    (p : ℕ) (hp : 0<p) : IntegrableOn (fun x : ℝ => x*|f x|^p) (Ioi 0) := by
  have hB : 0≤B := by
    have h := (le_div_iff₀ (by norm_num : 0<(2:ℝ)^3)).mp ((abs_nonneg _).trans (hard 2 (by norm_num)))
    simpa using h
  have meas : Measurable (fun x : ℝ => x*|f x|^p) := measurable_id.mul ((continuous_abs.measurable.comp hf).pow_const p)
  have lo : IntegrableOn (fun x : ℝ => x*|f x|^p) (Ioc 0 1) := by
    have hc := integrableOn_const (μ:=(volume : Measure ℝ)) (s:=Ioc (0:ℝ) 1) (C:=S^p) measure_Ioc_lt_top.ne (by simp)
    refine Integrable.mono' hc (meas.aestronglyMeasurable (μ:=volume.restrict (Ioc (0:ℝ) 1))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg hx.1.le (pow_nonneg (abs_nonneg _) _))]
    exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) hx.2).trans (pow_le_pow_left₀ (abs_nonneg _) (soft x hx) p)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have major := (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) zero_lt_one).const_mul (B^n*B)
  have hi : IntegrableOn (fun x : ℝ => x*|f x|^(n+1)) (Ioi 1) := by
    refine Integrable.mono' major (meas.aestronglyMeasurable (μ:=volume.restrict (Ioi (1:ℝ)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 1<x at hx
    have xp := zero_lt_one.trans hx
    have cube : 1≤x^3 := one_le_pow₀ hx.le
    have le := (hard x hx).trans (div_le_self hB cube)
    rw [Real.norm_of_nonneg (mul_nonneg xp.le (pow_nonneg (abs_nonneg _) _)),pow_succ,Real.rpow_neg xp.le,Real.rpow_ofNat]
    calc _ ≤ x*(B^n*(B/x^3)) := by gcongr; exact hard x hx
         _ = _ := by field_simp
  have cover : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by ext; simp
  rw [←cover,integrableOn_union]; exact ⟨lo,hi⟩

end UV.PhotonRings
