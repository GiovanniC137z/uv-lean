import UV.ZeroKuboVacJoint
import UV.ZeroKuboVacWeighted
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Convergence of the phases in Gaussian mean. A bound by two remains available independently of both the lift and the word length. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


theorem cosine_lip (q u v : ℝ) :
    |cos (q*u)-cos (q*v)| ≤ |q| * |u-v| := by
  let b := (q*u+q*v)/2
  let c := q*(u-v)/2
  have h : cos (q*u)-cos (q*v) = -(2*sin b*sin c) := by
    rw [show q*u=b+c by unfold b c;ring,show q*v=b-c by unfold b c;ring,
      Real.cos_add,Real.cos_sub]
    ring
  rw [h,abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (mul_le_mul (mul_le_of_le_one_right (by norm_num : (0:ℝ)≤2)
    (abs_sin_le_one b)) (abs_sin_le_abs (x:=c)) (abs_nonneg _) (by norm_num))
  rw [show c=q*(u-v)/2 from rfl,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

theorem mean_norm {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hi : Integrable (fun x => f x ^2) μ) :
    (∫ x,|f x| ∂μ) ≤ √(∫ x,f x^2 ∂μ) := by
  have hh := weighted (k:=fun _ : X => (1:ℝ)) (f:=fun x => |f x|)
    (integrable_const (μ:=μ) _) (by simpa only [abs_one,one_mul,sq_abs] using hi)
  simp [integral_const,measureReal_def] at hh
  exact (le_abs_self _).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hh)

variable {R a : ℝ} (hr : 0<R) (ha : 0<a) (q : ℝ) {k : ℕ} (P : Path k)

def oscillation (hr : 0<R) (ha : 0<a) (q : ℝ) (n : ℕ) (P : Path k) (x : Sample) :=
  |cos (q*truncated hr a n (P,x))-cos (q*actual hr ha k (P,x))|

theorem osc_meas (k n : ℕ) :
    Measurable (Function.uncurry (oscillation (k:=k) hr ha q n)) :=
  ((measurable_const.mul (partial_meas hr a k n)).cos.sub
    (measurable_const.mul (exact_meas hr ha k)).cos).abs

theorem osc_bound (n : ℕ) (x : Sample) : |oscillation hr ha q n P x|≤2 := by
  rw [oscillation,abs_abs]
  exact (abs_sub _ _).trans ((add_le_add (abs_cos_le_one _) (abs_cos_le_one _)).trans_eq
    (by norm_num))

theorem osc_int (n : ℕ) : Integrable (oscillation hr ha q n P) (white Key) :=
  (integrable_const 2).mono' ((osc_meas hr ha q k n).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (osc_bound hr ha q P n x))

theorem osc_limit :
    Tendsto (fun n => ∫ x,oscillation hr ha q n P x ∂white Key) atTop (𝓝 0) := by
  have h := (phase_L2 hr ha P).sqrt.const_mul |q|
  rw [Real.sqrt_zero,mul_zero] at h
  apply squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) _ h
  intro n
  let f := fun x => truncated hr a n (P,x)-actual hr ha k (P,x)
  have hi : Integrable (fun x => f x ^2) (white Key) :=
    (norm_as_square (finite_ae hr a n P) (exact_ae hr ha P)).1
  have hm : Measurable f := ((partial_meas hr a k n).sub (exact_meas hr ha k)).comp
    (measurable_const.prodMk measurable_id)
  have hf := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi).integrable
    (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mean_norm hi) (abs_nonneg q))
  rw [←integral_const_mul]
  exact integral_mono (osc_int hr ha q P n) (hf.abs.const_mul _) (fun _ => cosine_lip ..)

end UV.SlabPhoton.Vacuum
