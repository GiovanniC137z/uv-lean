import UV.OpticalStateTracePolar

/-! The integrated insertion is a bounded sesquilinear form on the actual radial and angular L² space. The endpoint laws transport the almost-everywhere identities for L² representatives. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}

structure Ends (μ : Measure Z) (F : State → State → Z → ℂ) where
  left : Z → Polar
  right : Z → Polar
  left_q : Measure.QuasiMeasurePreserving left μ stationary
  right_q : Measure.QuasiMeasurePreserving right μ stationary
  factor : Z → ℂ
  eq : ∀ v w z, F v w z = conj (v (left z)) * factor z * w (right z)
  int : ∀ v w, Integrable (F v w) μ

namespace Ends
variable {F : State → State → Z → ℂ} (A : Ends μ F)

def value (μ : Measure Z) (F : State → State → Z → ℂ) (v w : State) : ℂ := ∫ z,F v w z ∂μ

include A in
theorem right_add (v w u : State) : value μ F v (w+u) = value μ F v w + value μ F v u := by
  rw [value,value,value,←integral_add (A.int v w) (A.int v u)]
  apply integral_congr_ae
  filter_upwards [A.right_q.ae (Lp.coeFn_add w u)] with z hz
  simp only [A.eq,hz,Pi.add_apply,mul_add]

include A in
theorem left_add (v w u : State) : value μ F (v+w) u = value μ F v u + value μ F w u := by
  rw [value,value,value,←integral_add (A.int v u) (A.int w u)]
  apply integral_congr_ae
  filter_upwards [A.left_q.ae (Lp.coeFn_add v w)] with z hz
  simp only [A.eq,hz,Pi.add_apply,map_add,add_mul]

include A in
theorem right_scale (a : ℂ) (v w : State) : value μ F v (a • w) = a * value μ F v w := by
  rw [value,value,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [A.right_q.ae (Lp.coeFn_smul a w)] with z hz
  simp only [A.eq,hz,Pi.smul_apply,smul_eq_mul]
  ring

include A in
theorem left_scale (a : ℂ) (v w : State) : value μ F (a • v) w = conj a * value μ F v w := by
  rw [value,value,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [A.left_q.ae (Lp.coeFn_smul a v)] with z hz
  simp only [A.eq,hz,Pi.smul_apply,smul_eq_mul,map_mul]
  ring

end Ends

end UV.OpticalMoment.StateTrace
