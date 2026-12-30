import UV.CriticalWilsonLogVariation
import UV.CriticalWilsonLogIdentity

/-! Second variation under real skew motion, with the full trace term and the contribution of the moving tangent. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


def quadratic (a b : HSKernel I) :=
  2*‖b‖^2 + 2*(tr (times (R a) b) (times (R a) b)).re

variable {a b : HSKernel I}

theorem Skew.quadratic_range (h : Skew a) (b : HSKernel I) :
    0 ≤ quadratic a b ∧ quadratic a b ≤ 4*‖b‖^2 := by
  let d := times (R a) b
  have q : |(tr d d).re| ≤ ‖b‖^2 := by
    apply (Complex.abs_re_le_norm _).trans
    apply (tr_bound _ _).trans
    rw [←sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.contract b) 2
  change 0 ≤ 2*‖b‖^2+2*(tr d d).re ∧ 2*‖b‖^2+2*(tr d d).re ≤ 4*‖b‖^2
  constructor <;> linarith only [(abs_le.mp q).1,(abs_le.mp q).2]

theorem Skew.quadratic_form (h : Skew a) (k : Skew b) :
    2*inner ℝ (b-changeR a b) b = quadratic a b := by
  have q : tr (changeR a b) b = tr (times (R a) b) (times (R a) b) := by
    apply tr_ext
    rw [changeR_op h,times_op,mul_assoc]
  rw [inner_sub_left,real_inner_self_eq_norm_sq,quadratic,←q,k.real_trace]
  ring

variable [DecidableEq I] {f u : ℝ → HSKernel I} {t : ℝ} {c : HSKernel I}

theorem motion (h : ∀ y, Skew (f y)) (k : ∀ y, Skew (u y))
    (d : HasDerivAt f (u t) t) (e : HasDerivAt u c t) (kc : Skew c) :
    HasDerivAt (fun y => fderiv ℝ Q (f y) (u y))
      (quadratic (f t) (u t) + fderiv ℝ Q (f t) c) t := by
  simp_rw [fun y => (h y).form (k y)]
  have j := ((d.sub (correction_path d (h t))).inner ℝ e).const_mul 2
  apply j.congr_deriv
  rw [Pi.sub_apply,(h t).form kc,← (h t).quadratic_form (k t)]
  ring


end UV.CriticalWilson.LogDeficit
