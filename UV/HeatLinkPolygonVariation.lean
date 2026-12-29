import UV.HeatLinkPolygonPhase

/-! Uniform absolute bound on the twice marked Wilson product after integration over its base point. Both spin and heat factors can be kept outside this phase estimate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Polygon

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.ExtendCurvaturePotential UV.NextCurvatureLaw UV.CellSpectrum Periodic
open UV.CriticalWilson.Modes
variable {R : ℝ} {D : ChordFrame}
variable (hr : 0 < R)
local notation "μR" => HeatLinkMarks.cellVolume (frame hr)
open UV.RelativeSoft.Chord
variable {n : ℕ} (B : Connection (frame hr)) (z : Fin n → V)
open UV.HeatBulk.Variation
variable (F : Connection (frame hr)) (e : ℝ)

theorem second_size (x : V) (t : ℝ) :
    ‖deriv (deriv (lifted hr F B z e x)) t‖ = e^2 * (J hr B z x)^2 := by
  rw [second,norm_mul,lifted,transport_eq,unit_size,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]

theorem phase_bound (w : Net (frame hr)) (cl : ∑ i,z i = (w:V))
    (mean : ∀ i : Fin 4,(∫ x,B.A x i ∂μR) = 0) (t : ℝ) :
    Integrable (fun x => ‖deriv (deriv (lifted hr F B z e x)) t‖) μR ∧
    (∫ x, ‖deriv (deriv (lifted hr F B z e x)) t‖ ∂μR) ≤
      e^2 * (1+(2*π)⁻¹)^2 * length z ^ 4 * gradientSquare hr B := by
  simp_rw [second_size]
  obtain ⟨u,p⟩ := winding hr B z w cl mean
  refine ⟨((memLp_two_iff_integrable_sq u.1).mp u).const_mul _,?_⟩
  rw [integral_const_mul]
  have y := pow_le_pow_left₀ (sqrt_nonneg _) p 2
  rw [Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _),mul_pow,mul_pow,
    Real.sq_sqrt (nonneg hr B)] at y
  exact (mul_le_mul_of_nonneg_left y (sq_nonneg e)).trans_eq (by ring)


end UV.SlabPhoton.Polygon
