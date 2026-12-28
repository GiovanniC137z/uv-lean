import UV.OpticalEndpointRatio
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The occupied diagonal determinant divided by the onsite vacuum. The modulus is bounded below by one and above by the exponential of the actual integrated symbol. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m t : ℝ}

def area (V : ℝ→ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t,‖V s‖

theorem area_d (v : Continuous V) (t : ℝ) : HasDerivAt (area V) ‖V t‖ t :=
  intervalIntegral.integral_hasDerivAt_right (v.norm.intervalIntegrable 0 t)
    v.norm.stronglyMeasurable.stronglyMeasurableAtFilter v.norm.continuousAt

theorem mass_ge (hm : 0<m) (v : Continuous V) (ht : 0≤t) : 1≤mass m V t :=
  (flux_one hm v ht).trans ((sub_le_self _ (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _)))

theorem slope_bound (hm : 0<m) (V : ℝ→ℂ) (t : ℝ) :
    2*m*flux m V t+4*off m V t ≤ 2*(m+‖V t‖)*mass m V t := by
  have a:=off_le m V t
  unfold flux mass
  nlinarith only [a,mul_nonneg hm.le (sq_nonneg ‖x m V t‖),
    mul_nonneg (norm_nonneg (V t)) (sq_nonneg (‖y m V t‖-‖x m V t‖))]

theorem growth (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    mass m V t ≤ exp (2*(m*t+area V t)) := by
  let G (s : ℝ) := Real.log (mass m V s) - 2*(m*s+area V s)
  have h : AntitoneOn G (Ici 0) := by
    apply flow_quant
    intro s hs
    have p:=zero_lt_one.trans_le (mass_ge hm v hs)
    refine ⟨_,?_,((dmass m v s).log p.ne').sub
      ((((hasDerivAt_id' s).const_mul m).add (area_d v s)).const_mul 2)⟩
    rw [sub_nonpos,div_le_iff₀ p,mul_one]
    exact slope_bound hm V s
  have e : G 0 = 0 := by simp [G,mass,area,x_zero m v,y_zero m v]
  exact (Real.log_le_iff_le_exp (zero_lt_one.trans_le (mass_ge hm v ht))).mp
    (sub_nonpos.mp ((h (mem_Ici.mpr le_rfl) ht ht).trans_eq e))

def diagonal (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := (exp (-(m*t)):ℂ)*y m V t

theorem vacuum_band (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    1≤‖diagonal m V t‖ ∧ ‖diagonal m V t‖≤exp (area V t) := by
  rw [diagonal,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _)]
  refine ⟨normalized_lower hm v ht,?_⟩
  have h : ‖y m V t‖^2 ≤ exp (m*t+area V t)^2 := by
    rw [sq (exp _),←exp_add,←two_mul]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (growth hm v ht)
  have b : ‖y m V t‖ ≤ exp (m*t+area V t) := by
    nlinarith only [h,norm_nonneg (y m V t),exp_nonneg (m*t+area V t)]
  exact (mul_le_mul_of_nonneg_left b (exp_nonneg _)).trans_eq (by rw [←exp_add,neg_add_cancel_left])

end Flow

end UV.OpticalMoment
