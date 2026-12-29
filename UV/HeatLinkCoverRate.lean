import UV.HeatLinkCoverDecay
import UV.ZeroKuboSpinMass

/-! The same rate satisfies the integral smallness requirement for the spin operator norm used in the manuscript. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
open Periodic
local notation "μ₀" => (volume.prod (Measure.count : Measure (Fin 4)) : Measure SpinPoint)
local notation "H₀" => Lp ℂ 2 μ₀
variable {b : Frame} {a m v η : ℝ} {A : V → V}
variable (ha : 0<a) (e : ℝ) (hA : Continuous A)

open scoped Matrix.Norms.L2Operator

include ha in
theorem admissible (hm : 0<m) :
    let f := fun z => ‖spinKernel a z‖ * (exp (rate a m*‖z‖)-1)
    Integrable f ∧ (∫ z, f z) < m/2 := by
  intro f
  have hn := rate_pos a hm
  have hr := rate_le a m
  have h (z : V) : ‖f z‖ ≤ rate a m * peak a * fade 2 z := by
    let r := ‖z‖
    let q := rate a m * r
    have qp : 0 ≤ q := mul_nonneg hn.le (norm_nonneg _)
    have t : |exp q-1| ≤ rate a m * exp (2*r) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr qp))]
      have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-q)) (exp_pos q).le
      rw [←exp_add,neg_add_cancel,exp_zero] at hh
      apply (show exp q-1 ≤ q*exp q by linarith).trans
      rw [two_mul,exp_add,←mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (by linarith [add_one_le_exp r] : r ≤ exp r) hn.le)
        (exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg _) hr))
        (exp_pos _).le (by positivity)
    have s : ‖spinKernel a z‖ ≤ liftSize a z := by
      rw [spin_norm ha,liftSize]
      have := density_pos ha z
      field_simp
      nlinarith [norm_nonneg z]
    unfold f
    rw [norm_mul,Real.norm_of_nonneg (norm_nonneg _),Real.norm_eq_abs,mul_comm]
    apply (mul_le_mul t (s.trans (fade_major ha _)) (norm_nonneg _) (by positivity)).trans_eq
    rw [mul_mul_mul_comm,fade,fade,←exp_add]
    dsimp only [r]
    congr 2
    ring
  have i : Integrable f := by
    apply ((fade_int (show (0:ℝ)<2 by norm_num)).const_mul _).mono'
    · unfold f
      simp_rw [spin_norm ha,density_eq]
      fun_prop
    exact ae_of_all _ h
  refine ⟨i,?_⟩
  apply (integral_mono i ((fade_int (show (0:ℝ)<2 by norm_num)).const_mul
    (rate a m*peak a)) fun z => (le_abs_self _).trans (h z)).trans_lt
  rw [integral_const_mul]
  apply lt_of_le_of_lt _ (small a hm)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hn.le (peak_nonneg a))
  change mass 2 ≤ _
  linarith [mass_nonneg 2]

end UV.SlabPhoton.Cover
