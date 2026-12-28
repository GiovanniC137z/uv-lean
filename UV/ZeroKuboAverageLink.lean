import UV.ZeroKuboLinkSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! After averaging, the winding cost uses only the quadratic input, the physical width and the periodic separation from the root. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.BoundedHop
variable {R a U : ℝ} {hr : 0<R} {B : Connection (frame hr)}
    (hB : Controlled B U) (e : ℝ) (o x u : V)

def expense (a : ℝ) (n : ℕ) := liftCost a n*pixels (2*a)
theorem expense_nn (a : ℝ) (n : ℕ) : 0≤expense a n :=
  mul_nonneg (lift_cost_pos ..) (pixels_nonneg _)

def meter (b : Frame) (a : ℝ) (o x u : V) (v : Net b) :=
  (‖path x u v‖^2*liftSize a (path x u v))*sep b o x^2+
  ‖path x u v‖^4*liftSize a (path x u v)

theorem meter_sum {b : Frame} (hb : Spaced b) (ha : 0<a) :
    Summable (meter b a o x u) ∧
    (∑' v,meter b a o x u v) ≤ expense a 2*sep b o x^2 + expense a 4 := by
  obtain ⟨hs,hu⟩ := folded_moment hb ha x u 2
  obtain ⟨ht,hv⟩ := folded_moment hb ha x u 4
  refine ⟨(hs.mul_right _).add ht,?_⟩
  unfold meter
  rw [(hs.mul_right _).tsum_add ht,tsum_mul_right]
  exact add_le_add (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) hv

include hB
theorem mark_integral (a : ℝ) (v : Net (frame hr)) :
    Integrable (price B e o x u a v) (cellVolume (frame hr)) ∧
    (∫ y,price B e o x u a v y ∂cellVolume (frame hr)) ≤
      8*e^2*U*meter (frame hr) a o x u v := by
  obtain ⟨hi,hh⟩ := mark_price hB o x u v
  have he : price B e o x u a v = fun y =>
      liftSize a (path x u v)*(e^2*link R B.A o x u (path x u v) y^2) := by
    funext y;rw [price,mul_pow]
  rw [he]
  refine ⟨(hi.const_mul (e^2)).const_mul (liftSize a (path x u v)),?_⟩
  rw [integral_const_mul,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    (lift_nn a (path x u v))).trans_eq
  unfold meter;ring

theorem toll_price (hb : Spaced (frame hr)) (ha : 0<a) :
    (∫ y,toll B e o x u a y ∂cellVolume (frame hr)) ≤
      8*e^2*U*(expense a 2*sep (frame hr) o x^2+expense a 4) := by
  let μ := cellVolume (frame hr)
  let f := price B e o x u a
  have hi : ∀ v,Integrable (f v) μ := fun v => (mark_integral hB e o x u a v).1
  obtain ⟨hs,hv⟩ := meter_sum o x u hb ha
  have hm := hs.mul_left (8*e^2*U)
  have ht : Summable (fun v => ∫ y,f v y ∂μ) :=
    hm.of_nonneg_of_le (fun v => integral_nonneg fun y => price_nn ..)
      (fun v => (mark_integral hB e o x u a v).2)
  have hu : Summable (fun v => ∫ y,‖f v y‖ ∂μ) := by
    simp only [f,Real.norm_of_nonneg (price_nn ..)]
    exact ht
  unfold toll
  rw [←integral_tsum_of_summable_integral_norm hi hu]
  apply (ht.tsum_le_tsum (fun v => (mark_integral hB e o x u a v).2) hm).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hv (mul_nonneg (by positivity) hB.nonneg)

end UV.SlabPhoton.Periodic
