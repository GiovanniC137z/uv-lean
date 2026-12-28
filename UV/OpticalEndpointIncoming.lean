import UV.OpticalEndpointUniform

/-! The incoming transfer solves the exact carrier equation with the occupied onsite initial condition. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable (m : ℝ) {V : ℝ→ℂ}

theorem series_fixed (v : Continuous V) (t : ℝ) :
    series m V t = ((0,1):Pair) + ∫ s in (0:ℝ)..t,drive m (V s) (series m V s) := by
  obtain ⟨C,h,b⟩ := disk_bound m v |t|
  have a : ∀ s∈uIoc 0 t,|s|≤|t| := by
    intro s hs
    rcases le_total 0 t with p|p
    · rw [uIoc_of_le p] at hs
      rw [abs_of_nonneg p,abs_of_pos hs.1]
      exact hs.2
    · rw [uIoc_of_ge p] at hs
      rw [abs_of_nonpos hs.2,abs_of_nonpos p]
      exact neg_le_neg hs.1.le
  let f (n : ℕ) (s : ℝ) := drive m (V s) (iter m V n s)
  have lim : HasSum (fun n => iter m V (n+1) t)
      (∫ s in (0:ℝ)..t,drive m (V s) (series m V s)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F:=f) (f:=fun s=>drive m (V s) (series m V s))
      (fun n _=>C*lump C n |t|) (fun n=>(driven m v (iter_ct m V v n)).aestronglyMeasurable)
      (fun n=>ae_of_all _ fun s hs=>?_) (ae_of_all _ fun s _=>?_) intervalIntegrable_const
      (ae_of_all _ fun s _=>?_)
    · exact (velocity ..).trans (mul_le_mul (b s (a s hs)) (iter_disk h b n (a s hs)) (norm_nonneg _) h)
    · exact (Real.summable_pow_div_factorial (C*|t|)).mul_left C
    · exact (series_sum m v s).mapL (drive m (V s)).toContinuousLinearMap
  have hsum := (series_sum m v t).summable
  rw [series,hsum.tsum_eq_zero_add,lim.tsum_eq]
  rfl

theorem series_zero (v : Continuous V) : series m V 0=(0,1) := by
  rw [series_fixed m v,intervalIntegral.integral_same,add_zero]

theorem series_deriv (v : Continuous V) (t : ℝ) :
    HasDerivAt (series m V) (drive m (V t) (series m V t)) t := by
  have h := driven m v (series_ct m v)
  have g := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have e : series m V = fun u=> ((0,1):Pair) + ∫ s in (0:ℝ)..u,drive m (V s) (series m V s) :=
    funext (series_fixed m v)
  exact (g.const_add ((0,1):Pair)).congr_of_eventuallyEq (.of_forall fun s=>congrFun e s)

def x (V : ℝ→ℂ) (t : ℝ) := (series m V t).1
def y (V : ℝ→ℂ) (t : ℝ) := (series m V t).2

theorem x_zero (v : Continuous V) : x m V 0=0 := by rw [x,series_zero m v]
theorem y_zero (v : Continuous V) : y m V 0=1 := by rw [y,series_zero m v]

theorem dx (v : Continuous V) (t : ℝ) :
    HasDerivAt (x m V) (-m*x m V t+V t*y m V t) t :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (series_deriv m v t)

theorem dy (v : Continuous V) (t : ℝ) :
    HasDerivAt (y m V) (conj (V t)*x m V t+m*y m V t) t :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (series_deriv m v t)

end Flow

end UV.OpticalMoment
