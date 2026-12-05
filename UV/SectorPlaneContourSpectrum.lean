import UV.SectorPlaneContourOrdering
import UV.ResumeConePole

/-! Physical free Wightman sheets in the signed-carrier Fourier convention.
Each sheet has unit residue and the unnormalised Fourier delta has weight 2π. -/
noncomputable section
namespace UV.SectorPlane
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E]

def Plane.freeWightmanGreater (d : Plane E) (m : ℝ) (f : (ℝ × Spatial) → ℝ) : ℝ :=
  2 * Real.pi * ∫ p : Spatial, f (sectorSign d.s * shellFrequency m p, p) / (2 * shellFrequency m p)

/-- Reversal acts on the spatial components as well as the signed GT coefficient. -/
def Plane.freeWightmanLesser (d : Plane E) (m : ℝ) (f : (ℝ × Spatial) → ℝ) : ℝ :=
  d.freeWightmanGreater m (fun q => f (-q))

theorem Plane.free_wightman_reflection (d : Plane E) (m : ℝ) (f : (ℝ × Spatial) → ℝ) :
    d.freeWightmanLesser m f = 2 * Real.pi * ∫ p : Spatial,
      f (-(sectorSign d.s * shellFrequency m p), p) / (2 * shellFrequency m p) := by
  unfold Plane.freeWightmanLesser Plane.freeWightmanGreater
  congr 1
  have h := integral_neg_eq_self (fun p : Spatial =>
    f (-(sectorSign d.s * shellFrequency m p), p) / (2 * shellFrequency m p)) volume
  simpa only [shellFrequency, norm_neg] using h

/-- The positive oriented selector on the full shell equals the greater
function; reflecting it gives the lesser sheet. The zero-frequency tip
contributes zero to the coarea integrals, also at zero mass. -/
theorem Plane.free_wightman_sheets (d : Plane E) (m : ℝ) (f : (ℝ × Spatial) → ℝ) :
    d.freeWightmanGreater m f = 2 * Real.pi * fullShellTest m
      (fun q => contourStep (d.orientedGT q.1) * f q) ∧
    d.freeWightmanLesser m f = d.freeWightmanGreater m (fun q => f (-q)) ∧
    d.freeWightmanGreater m f + d.freeWightmanLesser m f = 2 * Real.pi * fullShellTest m f := by
  have hp (p : Spatial) (hp : 0 < shellFrequency m p) :
      contourStep (shellFrequency m p) = 1 ∧ contourStep (-(shellFrequency m p)) = 0 := by
    simp [contourStep, hp, hp.not_gt]
  have both (p : Spatial) (u v : ℝ) :
      contourStep (shellFrequency m p) * u / (2 * shellFrequency m p) = u / (2 * shellFrequency m p) ∧
      contourStep (-shellFrequency m p) * v / (2 * shellFrequency m p) = 0 := by
    rcases (Real.sqrt_nonneg (‖p‖ ^ 2 + m ^ 2)).eq_or_lt with hz | h
    · change 0 = shellFrequency m p at hz
      simp [← hz]
    · obtain ⟨h₁, h₂⟩ := hp p h
      simp [h₁, h₂]
  have hgt (p : Spatial) (u : ℝ) := (both p u 0).1
  have hlt (p : Spatial) (v : ℝ) := (both p 0 v).2
  constructor
  · unfold Plane.freeWightmanGreater fullShellTest Plane.orientedGT
    cases d.s <;> simp [sectorSign, hgt, hlt]
  · refine ⟨rfl, ?_⟩
    rw [d.free_wightman_reflection]
    unfold Plane.freeWightmanGreater fullShellTest
    cases d.s <;> simp only [sectorSign, one_mul, neg_one_mul, neg_neg] <;> ring

theorem Plane.free_wightman_positive (d : Plane E) (m : ℝ) {f : (ℝ × Spatial) → ℝ}
    (hf : ∀ q, 0 ≤ f q) : 0 ≤ d.freeWightmanGreater m f ∧ 0 ≤ d.freeWightmanLesser m f := by
  have pos (g : (ℝ × Spatial) → ℝ) (hg : ∀ q, 0 ≤ g q) : 0 ≤ d.freeWightmanGreater m g :=
    mul_nonneg (by positivity) (integral_nonneg fun p =>
      div_nonneg (hg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  exact ⟨pos f hf, pos _ fun q => hf (-q)⟩

end UV.SectorPlane
