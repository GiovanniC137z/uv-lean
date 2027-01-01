import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Separating the pole of the open matrix transport on each squared
singular slot. K† sits on the right, even for a noncommuting carrier. -/
noncomputable section
namespace UV.EditionOrdered
open Filter Metric Set
open scoped Topology

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def pref (a m : ℝ) (C : ℂ → B) (z : ℂ) :=
  (((z + a) ^ (((1/2:ℝ):ℂ)))/m) • Ring.inverse (C z)

theorem regular {a m : ℝ} (ha : 0<a) {C : ℂ → B} (hC : AnalyticAt ℂ C 0)
    (h0 : IsUnit (C 0)) : AnalyticAt ℂ (dslope (pref a m C) 0) 0 := by
  have hf : AnalyticAt ℂ (fun z : ℂ => z + a) 0 := analyticAt_id.add analyticAt_const
  have hi : AnalyticAt ℂ Ring.inverse (C 0) := by
    simpa only [h0.unit_spec] using (analyticAt_inverse (𝕜:=ℂ) h0.unit)
  have hp : AnalyticAt ℂ (pref a m C) 0 := by
    unfold pref
    simp only [div_eq_mul_inv]
    exact ((hf.cpow analyticAt_const (by simp [Complex.slitPlane,ha])).mul
      analyticAt_const).fun_smul (hi.comp hC)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hp.eventually_analyticAt
  exact ((Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr
    (show AnalyticOnNhd ℂ (pref a m C) (ball 0 r) from fun _ hx =>
      hb hx).differentiableOn).analyticAt (ball_mem_nhds _ hr)

omit [CompleteSpace B] in
theorem quotient (a m : ℝ) (C : ℂ → B) {z : ℂ} (hz : z ≠ 0) :
    dslope (pref a m C) 0 z = z⁻¹ • (pref a m C z - pref a m C 0) := by
  rw [←sub_smul_dslope,sub_zero,inv_smul_smul₀ hz]

omit [CompleteSpace B] in
theorem pref_real (m : ℝ) (C : ℂ → B) {a z : ℝ} (hz : 0 ≤ z+a) :
    pref a m C z = ((Real.sqrt (z+a)/m:ℝ):ℂ) • Ring.inverse (C z) := by
  simp only [pref,Real.sqrt_eq_rpow,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_cpow hz]

/- Starting with V(z)=√(z/(z+a)) C(z), explicitly invert the bilinear
m K H⁻¹ᐟ² V(H) on a positive slot H=K†K=zI. -/
omit [CompleteSpace B] in
theorem split_pole {a m z : ℝ} (ha : 0<a) (hm : 0<m) (hz : 0<z)
    (C : ℂ → B) (hc : IsUnit (C z)) (K Kdag : B) (hu : IsUnit K)
    (hK : Kdag*K=(z:ℂ) • (1:B)) :
    let V := (Real.sqrt (z/(z+a)):ℂ) • C z
    let D := (↑(m/Real.sqrt z):ℂ) • (K * V)
    let R := (↑(Real.sqrt a/m):ℂ) • Ring.inverse (C 0)
    let J := dslope (pref a m C) 0
    IsUnit D ∧ Ring.inverse D = R * Ring.inverse K + J z * Kdag := by
  intro V D R J
  have dz : D = (↑(m/Real.sqrt (z+a)):ℂ) • (K * C z) := by
    dsimp only [D,V]
    rw [mul_smul_comm,smul_smul,←Complex.ofReal_mul,Real.sqrt_div hz.le]
    have h : m / Real.sqrt z * (Real.sqrt z / Real.sqrt (z+a)) = m / Real.sqrt (z+a) := by
      field_simp
    rw [h]
  have huD : IsUnit D := by
    rw [dz]
    rw [Algebra.smul_def]
    have hn : (↑(m / Real.sqrt (z+a)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact ((isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ B)).mul (hu.mul hc)
  refine ⟨huD,?_⟩
  have hR : R = pref a m C 0 := by
    simpa only [Complex.ofReal_zero,zero_add] using
      (pref_real m C (a:=a) (z:=0) (by positivity)).symm
  have hj : R + (z:ℂ) • J z = pref a m C z := by
    have h := sub_smul_dslope (pref a m C) 0 (z:ℂ)
    rw [sub_zero] at h
    rw [hR,show (z:ℂ) • J z = _ from h,add_sub_cancel]
  apply huD.mul_right_cancel
  rw [Ring.inverse_mul_cancel _ huD,dz,mul_smul_comm,←mul_assoc,add_mul,
    mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one,mul_assoc,hK,mul_smul_comm,mul_one,hj,
    pref_real m C (by positivity),smul_mul_assoc,Ring.inverse_mul_cancel _ hc,
    smul_smul,←Complex.ofReal_mul,div_mul_div_cancel₀ (by positivity),div_self hm.ne',
    Complex.ofReal_one,one_smul]

end UV.EditionOrdered
