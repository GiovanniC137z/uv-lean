import UV.HeatLinkCoverWilson
import UV.HeatLinkCoverWeighted

/-! The truncated distance has Lipschitz constant η, uniformly in the truncation. Exactly the uncapped value can be taken at the tested pair. -/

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

structure Profile (η : ℝ) where
  nn : 0 ≤ η
  le : η ≤ 1
  val : V → ℝ
  cont : Continuous val
  bounded : ∃ L, ∀ z, |val z| ≤ L
  lip : ∀ x y, |val x-val y| ≤ η*‖y-x‖

namespace Profile

def cut (hη : 0 ≤ η) (l : η ≤ 1) (x y : V) : Profile η where
  nn := hη
  le := l
  val t := η * min ‖t-y‖ ‖x-y‖
  cont := by fun_prop
  bounded := by
    refine ⟨η*‖x-y‖,fun t => ?_⟩
    rw [abs_of_nonneg (mul_nonneg hη (le_min (norm_nonneg _) (norm_nonneg _)))]
    exact mul_le_mul_of_nonneg_left (min_le_right ..) hη
  lip u v := by
    rw [←mul_sub,abs_mul,abs_of_nonneg hη]
    apply mul_le_mul_of_nonneg_left _ hη
    apply (abs_min_sub_min_le_max ..).trans
    rw [sub_self,abs_zero,max_eq_left (abs_nonneg _),norm_sub_rev v u]
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (u-y) (v-y)

variable (φ : Profile η)

def weight : Weight SpinPoint where
  val x := exp (φ.val x.1)
  measurable := Complex.measurable_ofReal.comp (φ.cont.measurable.comp measurable_fst).exp
  finite := by
    obtain ⟨L,h⟩ := φ.bounded
    refine ⟨exp L,fun x => ?_⟩
    rw [Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr ((le_abs_self _).trans (h _))

theorem cut_at (hη : 0 ≤ η) (l : η ≤ 1) (x y : SpinPoint) :
    let w := (cut hη l x.1 y.1).weight
    w.val y = 1 ∧ ‖w.val x‖ = exp (η*‖y.1-x.1‖) := by
  simp only [weight,cut,sub_self,norm_zero,min_eq_left (norm_nonneg _),mul_zero,exp_zero,
    Complex.ofReal_one,min_self,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
    norm_sub_rev x.1 y.1,and_self]

theorem increase (x y : V) : exp (φ.val x-φ.val y) ≤ exp ‖y-x‖ :=
  exp_le_exp.mpr (((le_abs_self _).trans (φ.lip x y)).trans
    (mul_le_of_le_one_left (norm_nonneg _) φ.le))

theorem loss (x y : V) : |exp (φ.val x-φ.val y)-1| ≤ η * exp (2*‖y-x‖) := by
  let d := φ.val x-φ.val y
  let r := ‖y-x‖
  have t : |d| ≤ η*r := φ.lip x y
  have u : 0 ≤ r := norm_nonneg _
  have n := φ.nn
  have s : 1 ≤ exp r := one_le_exp_iff.mpr u
  have H : |exp d-1| ≤ η*r*exp r := by
    apply abs_le.mpr
    constructor
    · have p := mul_le_mul_of_nonneg_left s (mul_nonneg n u)
      linarith [Real.add_one_le_exp d,(abs_le.mp t).1]
    · have p : exp d - 1 ≤ d * exp d := by
        have z := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d)) (exp_pos d).le
        rw [←exp_add,neg_add_cancel,exp_zero] at z
        linarith
      exact p.trans (mul_le_mul (abs_le.mp t).2 (φ.increase _ _) (exp_pos d).le
        (mul_nonneg n u))
  apply H.trans
  rw [two_mul,exp_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp r] : r ≤ exp r) n) (exp_pos _).le

end Profile

end UV.SlabPhoton.Cover
