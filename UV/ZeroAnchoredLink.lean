import UV.HeatLinkSoftNovAnchor

/-! The sharp soft and hard estimates before charging a link.
The soft estimate vanishes at a constant probe, even when one or
both endpoints coincide with the diagonal anchor. -/

noncomputable section
open MeasureTheory Set Real UV.SectorPlane
open scoped RealInnerProductSpace
namespace UV.HeatLinkMarks

open private segment_distance from UV.HeatLinkSoftNovAnchor

variable (u : UnitVector OSFourSpace) (p x y z : OSFourSpace)

def softInsertion : ℂ := (⟪u.val,z-y⟫:ℂ) *
  ∫ t in (0:ℝ)..1, thinPlaneWave p (y+t • (z-y))-thinPlaneWave p x

def hardInsertion : ℂ := (⟪u.val,z-y⟫:ℂ) *
  ∫ t in (0:ℝ)..1, thinPlaneWave p (y+t • (z-y))

theorem soft_insertion_bound :
    ‖softInsertion u p x y z‖ ≤ ‖p‖ * ‖z-y‖ * (‖y-x‖+‖z-x‖) := by
  have h (t) (ht : t ∈ uIoc (0:ℝ) 1) :
      ‖thinPlaneWave p (y+t • (z-y))-thinPlaneWave p x‖ ≤ ‖p‖ * (‖y-x‖+‖z-x‖) := by
    rw [uIoc_of_le zero_le_one] at ht
    exact (anchored_wave_increment ..).trans (mul_le_mul_of_nonneg_left
      (segment_distance x y z ⟨ht.1.le,ht.2⟩) (norm_nonneg _))
  have hi : ‖∫ t in (0:ℝ)..1, thinPlaneWave p (y+t • (z-y))-thinPlaneWave p x‖ ≤
      ‖p‖ * (‖y-x‖+‖z-x‖) := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const h
  have hu : |⟪u.val,z-y⟫| ≤ ‖z-y‖ :=
    (abs_real_inner_le_norm ..).trans_eq (by rw [u.property,one_mul])
  rw [softInsertion,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul hu hi (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)

theorem hard_insertion_bound : ‖hardInsertion u p y z‖ ≤ ‖z-y‖ := by
  have h (t) (_ : t ∈ uIoc (0:ℝ) 1) :
      ‖thinPlaneWave p (y+t • (z-y))‖ ≤ 1 := (wilson_wave_norm ..).le
  have hi : ‖∫ t in (0:ℝ)..1, thinPlaneWave p (y+t • (z-y))‖ ≤ 1 := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const h
  have hu : |⟪u.val,z-y⟫| ≤ ‖z-y‖ :=
    (abs_real_inner_le_norm ..).trans_eq (by rw [u.property,one_mul])
  rw [hardInsertion,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans hu

theorem anchored_readout (a e : ℝ) : anchoredLink a e u p x y z =
    Complex.I * ((e*exp (-(a*‖p‖)):ℝ):ℂ) *
      (if ‖p‖ ≤ 1 then softInsertion u p x y z else hardInsertion u p y z) := by
  by_cases h : ‖p‖ ≤ 1 <;> simp [anchoredLink,softInsertion,hardInsertion,h,mul_assoc]

end UV.HeatLinkMarks