import UV.CriticalWilsonLogParabola

/-! Optimize the point on a comparison parabola. This gives the sharp constant 2√2 in the bound obtained from the scalar inequality. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


theorem square_root {u v w : ℝ → ℝ} {m : ℝ} (p : 0 < m)
    (d : ∀ t, HasDerivAt u (v t) t) (e : ∀ t, HasDerivAt v (w t) t)
    (h : ∀ t, w t ≤ 4*m^2) (z : ∀ t, 0 ≤ u t) :
    |v 0| ≤ 2*√2*√(u 0)*m := by
  let t := -(v 0)/(4*m^2)
  have r := (z t).trans (parabola d e h t)
  have a : (v 0)^2 ≤ 8*m^2*u 0 := by
    have eq : 8*m^2*(u 0+v 0*t+2*m^2*t^2) = 8*m^2*u 0 - (v 0)^2 := by
      unfold t
      field_simp
      ring
    exact sub_nonneg.mp (eq ▸ (mul_nonneg (by positivity : 0 ≤ 8*m^2) r))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,mul_pow,sq_sqrt (z 0),sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  linarith only [a]


end UV.CriticalWilson.LogDeficit
