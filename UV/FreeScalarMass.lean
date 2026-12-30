import UV.VariationFinishSpectral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Mass derivative of the ordinary free scalar determinant per unit
volume. Work at finite Euclidean radius before testing the UV tail. -/
noncomputable section
open Real MeasureTheory Set Filter UV.VariationFinish
open scoped Topology
namespace UV.FreeScalarMass

abbrev Space := EuclideanSpace ℝ (Fin 4)
def weight := 1/(2*(2*π)^4)
def density (a M s : ℝ) (k : Space) :=
  weight * log ((‖k‖^2+s) / transfer M a (‖k‖^2+s))
def slope (a M s r : ℝ) :=
  weight * (1/(r^2+s) + a/(2*√(r^2+s+M^2)))

theorem point {s : ℝ} (hs : 0<s) (a M : ℝ) (k : Space) :
    HasDerivAt (fun t => density a M t k) (slope a M s ‖k‖) s := by
  have h : HasDerivAt (fun t => ‖k‖^2+t) 1 s := (hasDerivAt_id' s).const_add _
  have hd := ((h.log (by positivity)).sub
    (((h.add_const (M^2)).sqrt (by positivity)).sub_const M |>.const_mul (-a))).const_mul weight
  have he : (fun t => density a M t k) =ᶠ[𝓝 s]
      (fun t => weight*(log (‖k‖^2+t)-(-a)*(√(‖k‖^2+t+M^2)-M))) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    unfold density transfer rate
    rw [log_div (by positivity) (exp_ne_zero _),log_exp]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  unfold slope
  ring

theorem finite_section {s a : ℝ} (hs : 0<s) (ha : 0<a) (M R : ℝ) :
    let B := Metric.closedBall (0:Space) R
    IntegrableOn (fun k : Space => slope a M s ‖k‖) B ∧
    HasDerivAt (fun t => ∫ k in B, density a M t k)
      (∫ k in B, slope a M s ‖k‖) s := by
  intro B
  let F' := fun t (k : Space) => slope a M t ‖k‖
  let b := weight*(1/(s/2) + a/(2*√(s/2)))
  have low {t : ℝ} (ht : t ∈ Metric.ball s (s/2)) : s/2 < t := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ht
    linarith
  have hc {t : ℝ} (ht : 0<t) : Continuous (density a M t) := by
    unfold density transfer rate
    fun_prop (disch := intros; positivity)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=density a M) (F':=F')
    (bound:=fun _ => b) (half_pos hs) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [lt_mem_nhds hs] with t ht using (hc ht).aestronglyMeasurable
  · exact (hc hs).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  · exact (by unfold F' slope; fun_prop : Measurable (F' s)).aestronglyMeasurable
  · refine ae_of_all _ (fun k t ht => ?_)
    have h := low ht
    have ht' := (half_pos hs).trans h
    have hw : 0<weight := by unfold weight; positivity
    unfold F' slope b
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (add_le_add
      (one_div_le_one_div_of_le (half_pos hs) (by nlinarith [sq_nonneg ‖k‖]))
      (div_le_div_of_nonneg_left ha.le (by positivity) ?_)) hw.le
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖k‖,sq_nonneg M])) (by norm_num)
  · exact integrableOn_const (measure_closedBall_lt_top.ne)
  · exact ae_of_all _ fun k t ht => point ((half_pos hs).trans (low ht)) _ _ _

end UV.FreeScalarMass
