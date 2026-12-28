import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Time-dependent off-diagonal hopping on one polarized pair. Construct the incoming column by a convergent ordered expansion without assuming small hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

abbrev Pair := ℂ × ℂ

def drive (m : ℝ) (w : ℂ) : Pair →ₗ[ℂ] Pair where
  toFun z := (-m*z.1+w*z.2,conj w*z.1+m*z.2)
  map_add' x y := by apply Prod.ext <;> simp [mul_add] <;> ring
  map_smul' c x := by
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; all_goals ring

theorem velocity (m : ℝ) (w : ℂ) (z : Pair) :
    ‖drive m w z‖ ≤ (|m|+‖w‖)*‖z‖ := by
  have a := norm_fst_le z
  have b := norm_snd_le z
  rw [add_mul,Prod.norm_def]
  apply max_le
  · refine (norm_add_le (-((m:ℂ))*z.1) (w*z.2)).trans ?_
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left a (abs_nonneg _))
      (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  · refine (norm_add_le (conj w*z.1) ((m:ℂ)*z.2)).trans ?_
    rw [norm_mul,RCLike.norm_conj,norm_mul,Complex.norm_real,Real.norm_eq_abs,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left b (abs_nonneg _))
      (mul_le_mul_of_nonneg_left a (norm_nonneg _))

theorem driven {V : ℝ→ℂ} {Z : ℝ→Pair} (m : ℝ) (v : Continuous V) (z : Continuous Z) :
    Continuous (fun s=>drive m (V s) (Z s)) :=
  ((continuous_const.mul z.fst).add (v.mul z.snd)).prodMk
    (((continuous_star.comp v).mul z.fst).add (continuous_const.mul z.snd))

variable (m : ℝ) (V : ℝ→ℂ)

def iter : ℕ→ℝ→Pair
  | 0, _ => (0,1)
  | n+1,t => ∫ s in (0:ℝ)..t,drive m (V s) (iter n s)

theorem iter_ct (v : Continuous V) (n : ℕ) : Continuous (iter m V n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact intervalIntegral.continuous_primitive (fun a b => (driven m v ih).intervalIntegrable a b) 0

def lump (C : ℝ) (n : ℕ) (t : ℝ) := (C*t)^n/(n.factorial:ℝ)

theorem next_lump (C : ℝ) (n : ℕ) (t : ℝ) :
    (∫ s in (0:ℝ)..t,C*lump C n s)=lump C (n+1) t := by
  simp only [lump,mul_pow]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero n),sub_zero,
    Nat.factorial_succ]
  push_cast
  rw [div_mul_eq_div_div]
  ring

end Flow

end UV.OpticalMoment
