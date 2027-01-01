import UV.EditionCarrier
import UV.NextFWPhase
import UV.OpenRadiativeCut
import UV.TwoBodySpatialPhaseSpace

/-! The scalar shell roots in the optical, elastic, radiative and two-body
calculations all give the norm of the same aligned GT momentum. Retain the
older function names so existing proof references keep resolving. -/

noncomputable section
namespace UV.SectorPlane
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def shellMagnitude (m : ℝ) (k : Spatial) : ℝ := Real.sqrt (‖k‖ ^ 2 + m ^ 2)

def Plane.shellGeoMomentum (d : Plane E) (m : ℝ) (k : Spatial) : E :=
  (sectorSign d.s * shellMagnitude m k) • (d.poleUnit : E)

/-- The shell vector carries the sector sign, while its norm is unsigned.
This includes the zero mode and never divides by the spatial or GT norm. -/
theorem Plane.shellGeoMomentum_spec (d : Plane E) (m : ℝ) (k : Spatial) :
    d.transverse (d.shellGeoMomentum m k) = 0 ∧
    ⟪(d.poleUnit : E), d.shellGeoMomentum m k⟫ = sectorSign d.s * shellMagnitude m k ∧
    shellSquare ⟪(d.poleUnit : E), d.shellGeoMomentum m k⟫ k = m ^ 2 ∧
    ‖d.shellGeoMomentum m k‖ = shellMagnitude m k := by
  have h : ⟪(d.poleUnit : E), d.shellGeoMomentum m k⟫ =
      sectorSign d.s * shellMagnitude m k := by
    rw [Plane.shellGeoMomentum, Plane.poleUnit, real_inner_smul_right, d.inner_carrier_self, mul_one]
  refine ⟨?_, h, ?_, ?_⟩
  · rw [Plane.transverse, ← show d.poleUnit = d.Ghat from rfl, h, Plane.shellGeoMomentum, sub_self]
  · rw [shellSquare, h, mul_pow, sectorSign_sq, one_mul, shellMagnitude, Real.sq_sqrt (by positivity)]
    ring
  · rw [Plane.shellGeoMomentum, norm_smul, d.poleUnit.property, mul_one, Real.norm_eq_abs,
      abs_mul, sectorSign_abs, one_mul, shellMagnitude, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- No factor of clock speed or ℏ appears in these natural-unit shell roots. -/
theorem Plane.natural_unit_shell_roots (d : Plane E) (m : ℝ) (k : Spatial) :
    let ω := ‖d.shellGeoMomentum m k‖
    UV.twoBodyOneParticleEnergy m k = ω ∧
    UV.FurtherOptical.energy m k = ω ∧
    Elastic.energy m ‖k‖ = ω ∧
    UV.OpenRadiativeCut.E m ‖k‖ = ω := by
  dsimp only
  rw [(d.shellGeoMomentum_spec m k).2.2.2]
  simp only [UV.twoBodyOneParticleEnergy, UV.FurtherOptical.energy, Elastic.energy,
    UV.OpenRadiativeCut.E, shellMagnitude, add_comm (m^2), and_self]

end UV.SectorPlane
