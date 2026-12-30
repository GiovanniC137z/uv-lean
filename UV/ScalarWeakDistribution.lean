import UV.ScalarWeakSufficient
import UV.ScalarWeakStable

/-! The full common-height construction for the square-root numerator, including the massless cone and tests crossing the axial sign change. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate
open UV.Carrier
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E]


theorem Plane.stable_joint_boundary (d : Plane E) (ε : Evolution)
    (K : TopologicalSpace.Compacts MassiveMomentum) {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) :
    d.JointBoundary ε (fun z => Complex.exp (-principalSqrt z)) a m K := by
  refine d.join_extractions ε K _ a m ?_
    (fun f => ⟨_,d.central_stable_limit ε ha hm f.contDiff f.compact_support⟩)
    (d.stable_scalar_distribution ε K ha hm)
  intro h
  exact (d.stable_half_coefficient_continuous ε a h).congr
    (fun w => (d.stable_scalar_kernel_readout ε ha h w).symm)

theorem Plane.JointBoundary.overlap {d : Plane E} {ε : Evolution}
    {K J : TopologicalSpace.Compacts MassiveMomentum} {φ : ℂ → ℂ} {a m : ℝ}
    (hK : d.JointBoundary ε φ a m K) (hJ : d.JointBoundary ε φ a m J)
    {f : CompactMomentumTest K} {g : CompactMomentumTest J}
    (h : g.value =ᵐ[volume] runningAxialTest f.value) :
    ∃ z : ℂ, WeakValue (d.rawWeight ε φ a m) g.value z ∧
      d.LineValue ε φ a m f.value (directed (d.linePhase ε * z)) := by
  obtain ⟨_,_,hr⟩ := hJ
  obtain ⟨_,_,hs⟩ := hK
  have h₁ := (hr g).1
  have h₂ := (hs f).2.2
  exact ⟨_,h₁,(d.signed_unsigned_agree ε φ a m h₂ h₁ h) ▸ h₂⟩

end UV.SectorPlane
