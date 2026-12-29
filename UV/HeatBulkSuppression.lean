import UV.HeatBulkSoftWindow

/-! Uniform transverse suppression for every sequence of nonzero lattice momenta approaching a fixed point in the punctured soft ball, at fixed real charge. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)


open UV.HeatMaxwell
theorem from_unit {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A:V→ₗ[ℝ]E)
    (p:V) (t:ℝ) (h:∀ u:ConeUnitDirection,⟪p,(lockedUnit u).val⟫=0 → ‖A (lockedUnit u).val‖^2≤t)
    (v:V) (s:⟪p,v⟫=0):‖A v‖^2≤t*‖v‖^2:=by
  by_cases z:v=0
  · simp [z]
  have d:=norm_pos_iff.mpr z
  let w:=‖v‖⁻¹ • v
  have w₁:‖w‖=1:=by rw [show w=‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),inv_mul_cancel₀ d.ne']
  let u:ConeUnitDirection:=⟨heatSectorCoordinates.symm w,(heatSectorCoordinates.symm.norm_map w).trans w₁⟩
  have l:(lockedUnit u).val=w:=heatSectorCoordinates.apply_symm_apply w
  have b:=h u (by rw [l,show w=‖v‖⁻¹ • v from rfl,real_inner_smul_right,s,mul_zero])
  rw [l,show w=‖v‖⁻¹ • v from rfl,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity),mul_comm] at b
  exact b

variable {r c:ℝ}
theorem suppression (reg:Regime a hm e r c) {t:ℕ→ℝ} (h:Tendsto t atTop atTop)
    (ht:∀ n,1≤t n) (k:ℕ→MeanZeroMode) {p:V} (hp:Tendsto (fun n=>momentum (t n) (k n)) atTop (𝓝 p))
    (z:p≠0) (b:‖p‖<r):
    ∀ᶠ n in atTop,∀ v:V,⟪momentum (t n) (k n),v⟫=0 →
      ‖readingMode (zero_lt_one.trans_le (ht n)) (ht n) ha m e (k n) v‖^2≤(1-c*e^2)*‖v‖^2:=by
  filter_upwards [cone_limit ha hm h hp z reg.soft b] with n g
  apply from_unit
  exact fun u x=>strict_unit _ _ ha hm e _ u reg x (g u x)

end Volume
end UV.HeatBulk
