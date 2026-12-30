import UV.ScalarWeakJoint
import UV.ScalarWeakUnsigned

/-! Construct the complete pair of boundary functionals at any nonnegative mass. The tests may cross both axial sheets. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate
open UV.Carrier
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E]


variable (d : Plane E) (ε : Evolution) (K : TopologicalSpace.Compacts MassiveMomentum)

theorem Plane.join_extractions (φ : ℂ → ℂ) (a m : ℝ)
    (hc : ∀ h, Continuous (d.scalarKernelReadout ε a φ h))
    (hR : ∀ f : CompactMomentumTest K, ∃ z, Tendsto (fun h : Height =>
      d.extractedResolventPair ε h φ a m f.value) poleBoundaryHeights (𝓝 z))
    (hS : ∃ T : CompactMomentumTest K →L[ℂ] ℂ, ∀ f : CompactMomentumTest K,
      Tendsto (fun h => d.scalarLinePairing ε h φ a m f.value)
        poleBoundaryHeights (𝓝 (directed (T f)))) :
    d.JointBoundary ε φ a m K := by
  have hw (h : Height) : Continuous (d.rawWeight ε φ a m h) :=
    ((hc h).comp shellSquare_continuous).mul
      ((d.pole_coefficient_continuous ε h).comp (massiveD_continuous m))
  rw [d.joint_distribution_iff ε φ a m K
    (fun h => (hw h).continuousOn.integrableOn_compact K.isCompact)]
  obtain ⟨T,hT⟩ := hS
  intro f
  rw [d.common_domain_iff]
  obtain ⟨z,hz⟩ := hR f
  refine ⟨⟨z,Eventually.of_forall fun h =>
    (f.val.1.continuous.mul (hw h)).integrable_of_hasCompactSupport f.compact_support.mul_right,hz⟩,
    _,Eventually.of_forall fun h => ?_,hT f⟩
  exact (d.testLine_integrable ε φ a m f.value h).mpr
    (d.running_kernel_pair_integrable ε h m (hc h) f.val.1.continuous f.compact_support)

theorem Plane.shell_joint_boundary (φ : ℂ → ℂ) (a : ℝ) {m : ℝ} (hm : 0 ≤ m)
    {F : ℝ → ℂ} (H : d.ShellKernelBounds ε (m^2) (d.scalarKernelReadout ε a φ) F) :
    d.JointBoundary ε φ a m K :=
  d.join_extractions ε K φ a m H.continuous_heights
    (fun f => ⟨_,d.unsigned_limit ε hm H f.contDiff f.compact_support⟩)
    (d.shell_bounded_scalar_distribution ε K φ a hm H)

theorem Plane.smooth_joint_boundary {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (a : ℝ) {m : ℝ} (hm : 0 ≤ m) : d.JointBoundary ε φ a m K :=
  d.shell_joint_boundary ε K φ a hm (d.scalar_kernel_bounds_of_contDiff ε a (m^2) hφ)

end UV.SectorPlane
