import UV.PairDiracGaussian

/-! Exact scalar heat identity. The fixed factors enter the same
functional calculus as the moving resolvent. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

theorem rim_cont (s : Bool) : Continuous (fun x => rim x s) := by
  unfold rim point
  fun_prop

theorem weighted_rim (s : Bool) (p : ℝ) :
    Integrable (fun x => weight (rim x s)/(rim x s-(p:ℂ))) := by
  refine costR_int.mono' ((Continuous.div
    ((show Continuous weight by unfold weight;fun_prop).comp (rim_cont s))
    ((rim_cont s).sub continuous_const) (fun x => no_zero x s p)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_div]
  apply (div_le_self (norm_nonneg _) (rim_far x s p)).trans
  simpa only [rim,point_re] using weight_bound _ (rim_mem x s)

theorem weighted_int (p : ℝ) : Integrable (boundary weight p) :=
  (weighted_rim false p).sub (weighted_rim true p)

theorem heat_value (p : ℝ) :
    ((Complex.I-(p:ℂ))⁻¹)^5 * (∫ x,boundary weight p x)/(2*Complex.I*Real.pi)=
      (Real.exp (-(p^2)) : ℂ) := by
  rw [contour_value weight_frame _ (weighted_int p),weight,Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_pow]
  have hp : Complex.I-(p:ℂ)≠0 := by simpa [rim,point] using no_zero 0 true p
  have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end UV.PairPlane.Diagonal
