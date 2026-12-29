import UV.HeatLinkPolygonCurrent

/-! Every marked side contributes at most its length times the total lifted length times the physical gradient norm. This includes steps of length zero. -/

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

variable {U : ℝ} (h : Controlled B U)
include h

theorem step_cost (i : Fin n) :
    Size μR (residual B.A 0 (start z i) (z i)) (‖z i‖ * length z * √U) := by
  obtain ⟨p,q⟩ := residual_price h 0 (start z i) (z i)
  have l := length_nn z
  refine size_of_square (residual_cont hr B _ _) p (by positivity) (q.trans ?_)
  rw [mul_pow,mul_pow,Real.sq_sqrt h.nonneg,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (prefix_length z i) 2) h.nonneg) (sq_nonneg _)

theorem remainder_size : Size μR (leftOver hr B z) (length z ^ 2 * √U) := by
  have p := sizes Finset.univ (step_cost hr B z h)
  simp only [← Finset.sum_mul] at p
  rw [pow_two]
  exact p

theorem base_size (w : V) : Size μR (baseTerm hr B w) (‖w‖ * R * √U) := by
  have hh := B.ha
  have c : Continuous (baseTerm hr B w) := continuous_const.inner hh
  have j : Integrable (fun x => ‖B.A x‖^2) (cellVolume (frame hr)) := by
    simpa only [add_zero] using base_int B 0
  have b (x : V) : baseTerm hr B w x ^ 2 ≤ ‖w‖^2 * ‖B.A x‖^2 := by
    rw [←mul_pow,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) 2
  have i : Integrable (fun x => baseTerm hr B w x ^ 2) (cellVolume (frame hr)) :=
    (j.const_mul _).mono' (c.pow 2).aestronglyMeasurable (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (sq_nonneg _)).le.trans (b x))
  apply size_of_square c i (by positivity)
  apply (integral_mono i (j.const_mul _) b).trans
  rw [integral_const_mul,mul_pow,mul_pow,Real.sq_sqrt h.nonneg,mul_assoc]
  exact mul_le_mul_of_nonneg_left h.base (sq_nonneg _)


end UV.SlabPhoton.Polygon
