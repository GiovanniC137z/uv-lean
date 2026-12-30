import UV.ScalarWeakUnsigned
import UV.SectorPlaneStableProduct
import UV.ScalarWeakLine

/-! The unmultiplied resolvent at the tip and at positive mass, with the actual principal stable-half numerator. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate
open UV.Carrier
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E]


theorem Plane.central_stable_limit (d : Plane E) (ε : Evolution)
    {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) {f : RawProbe}
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    Tendsto (fun h : Height => d.extractedResolventPair ε h
      (fun z => Complex.exp (-principalSqrt z)) a m f) poleBoundaryHeights
      (𝓝 (stableWeightedShellBoundary (d.eta ε) m (stableSideValue (d.eta ε) a) f)) := by
  have h := d.stable_weighted_simple_pole ε ε ε ha (le_refl 0) hm hf hs
  have e : stablePairSide (d.eta ε) (d.eta ε) a 0 = stableSideValue (d.eta ε) a := by
    ext1 w
    simp [stablePairSide,stableSideValue]
  rw [e] at h
  refine h.congr fun h => ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  have h0 : d.stableHalfCoefficient ε 0 (shellSquare q.1 q.2) h = 1 := by
    rw [Plane.stableHalfCoefficient,dif_pos h.property,d.stable_half_numerator_characters]
    simp
  simp only [stablePairWeight,h0,mul_one,mul_assoc,d.stable_scalar_kernel_readout ε ha]

end UV.SectorPlane
