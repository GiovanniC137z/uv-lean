import UV.ZeroKuboVacPayment
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The product measure here is the original winding count times the product of the vertex measures in the finite slab. It is kept fixed throughout the approximation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Polygon (n : ℕ) := (Fin n → Wind) × Walk n
def polygons (L R : ℝ) (n : ℕ) : Measure (Polygon n) := Measure.count.prod (law L R n)
instance (L R : ℝ) (n : ℕ) : SigmaFinite (polygons L R n) := by unfold polygons;infer_instance

variable {n : ℕ} {m σ g R : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R) (L : ℝ)
def stepsOf (R : ℝ) (P : Polygon n) := cycle R P.1 P.2
def signed (m σ g R : ℝ) (P : Polygon n) := sign m σ g (stepsOf R P)
def charge (B : Background R) (P : Polygon n) := line B P.1 P.2

theorem pieces {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable X] [MeasurableSingletonClass X] (f : X → Y → Z) (hf : ∀ x,Measurable (f x)) :
    Measurable (Function.uncurry f) := by
  exact measurable_from_prod_countable_right hf

theorem steps_meas (R : ℝ) (n : ℕ) : Measurable (stepsOf (n:=n) R) :=
  pieces (cycle R) (fun w => (cycle_cont R w).measurable)

theorem signed_meas (m σ g R : ℝ) (n : ℕ) : Measurable (signed (n:=n) m σ g R) :=
  (sign_meas m σ g n).comp (steps_meas R n)

theorem charge_meas (B : Background R) (n : ℕ) : Measurable (charge (n:=n) B) :=
  pieces (line B) (fun w => (line_cont B w).measurable)

theorem over_sum {f : Polygon n → ℝ≥0∞} (hf : Measurable f) (R L : ℝ) :
    (∫⁻ P,f P ∂polygons L R n) = ∑' w,∫⁻ v,f (w,v) ∂law L R n := by
  rw [polygons,lintegral_prod _ hf.aemeasurable,lintegral_count]

include hs hg hR in
theorem exchange {F : Step → Walk (n+1) → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {C : ℝ} (hC : 0≤C)
    (h : ∀ w d,(∫⁻ z,F z (ringWalk R w d) ∂slab L R)≤
      ENNReal.ofReal C*ENNReal.ofReal (cost m σ g R w d)) :
    (∑' w,∫⁻ v,F (v 0) (cycle R w v) ∂law L R (n+1)) ≤ ENNReal.ofReal (C*bill m σ g R n) := by
  have hr := zero_lt_one.trans_le hR
  apply (unroll hr L hF).trans
  rw [ENNReal.ofReal_mul hC,←integrated_cost hs hg hR,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro w
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (h w)

end UV.SlabPhoton.Vacuum
