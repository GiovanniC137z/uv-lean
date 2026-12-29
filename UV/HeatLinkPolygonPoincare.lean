import UV.HeatLinkPolygonSobolev

/-! Sharp Poincaré estimate in each component of a smooth zero-mean field. Every nontrivial winding has length at least 2πR. -/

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

theorem dual_coordinate (k : TorusMode) (j : Fin 4) :
    R * (physical hr).mom k j = (k j:ℝ) := by
  have a : frame hr j = (2*π*R) • (osAxis j).val := by
    ext i
    by_cases h : i=j <;> simp [frame_axis,osAxis,EuclideanSpace.single_apply,h]
  have d := (physical hr).pair j (ChargedDirichlet.modeVector k)
  change ⟪frame hr j,(physical hr).mom k⟫ = 2*π*(k j:ℝ) at d
  rw [a,real_inner_smul_left,axis_val,mul_assoc (2*π)] at d
  exact mul_left_cancel₀ (by positivity : 2*π≠0) d

theorem dual_gap (k : TorusMode) (hk : k ≠ 0) : 1 ≤ R * ‖(physical hr).mom k‖ := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hk
  have z : 1 ≤ |(k j:ℝ)| := by exact_mod_cast Int.one_le_abs (show k j ≠ 0 from hj)
  rw [←dual_coordinate hr,abs_mul,abs_of_pos hr] at z
  exact z.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ((physical hr).mom k) j) hr.le)

theorem winding_gap (w : Net (frame hr)) (hw : w ≠ 0) : 2*π*R ≤ ‖(w:V)‖ := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 4,(w:V) j ≠ 0 := by
    by_contra! hh
    apply hw
    ext i
    exact hh i
  obtain ⟨n,hn⟩ := grid hr w j
  have hu : 1 ≤ |(n:ℝ)| := by
    have ne : n ≠ 0 := by intro e; apply hj; simp [hn,e]
    exact_mod_cast Int.one_le_abs ne
  apply le_trans _ (PiLp.norm_apply_le (w:V) j)
  rw [Real.norm_eq_abs,hn,abs_mul,abs_of_pos (by positivity : 0<2*π*R)]
  exact le_mul_of_one_le_left (by positivity) hu

theorem poincare {f : V → ℂ} (h : Smooth (physical hr) f) (mean : (∫ x,f x ∂μR) = 0) :
    mass (physical hr) f ≤ R^2 * grad (physical hr) f := by
  refine hasSum_le (fun k => ?_) (parseval h) ((spectral h).mul_left _)
  by_cases e : k=0
  · have z : coeff (physical hr) f 0 = 0 := by
      simpa [coeff,phase,physical_frame] using mean
    simp [e,amplitude,z]
  have b := pow_le_pow_left₀ zero_le_one (dual_gap hr (-k) (neg_ne_zero.mpr e)) 2
  rw [one_pow,mul_pow] at b
  rw [←mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) b


end UV.SlabPhoton.Polygon
