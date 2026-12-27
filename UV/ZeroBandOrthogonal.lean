import UV.ZeroPulseBands
import UV.ZeroPlaneMatrix

/-! Fourier orthogonality prevents the two traveling characters
of the transverse standing wave from cancelling almost everywhere. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.FurtherCurvatureShell

variable (D : ChordFrame) (k : TorusMode)

theorem separate_signs (hk : k ≠ 0) (z w : ℂ)
    (h : ∀ᵐ x ∂cellVolume D.basis, phase (D.mom k) x * z + phase (-(D.mom k)) x * w = 0) :
    z = 0 := by
  have hneg : D.mom (-k) = -D.mom k := by
    rw [show -k = 0-k by simp,D.sub,D.zero,zero_sub]
  have hn : k ≠ -k := by
    intro he
    apply hk
    funext i
    have hi := congrFun he i
    change k i = -k i at hi
    change k i = 0
    omega
  have he : z • cellBasis D k + w • cellBasis D (-k) = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (z • cellBasis D k) (w • cellBasis D (-k)),
      Lp.coeFn_smul z (cellBasis D k),Lp.coeFn_smul w (cellBasis D (-k)),
      Lp.coeFn_zero ℂ 2 (cellVolume D.basis),cell_basis_wave D k,cell_basis_wave D (-k),h]
      with x ha hb hc hd hx hy hz
    rw [ha,Pi.add_apply,hb,hc,Pi.smul_apply,Pi.smul_apply,hx,hy,hd,Pi.zero_apply,
      smul_eq_mul,smul_eq_mul,normalizedWave,normalizedWave,hneg]
    linear_combination (((Real.sqrt (cellSize D.basis))⁻¹:ℝ):ℂ) * hz
  have hy := congrArg (fun v => ⟪cellBasis D k,v⟫) he
  simpa [inner_add_right,inner_smul_right,orthonormal_iff_ite.mp (cellBasis D).orthonormal,hn]
    using hy

theorem band_nonzero (hk : k ≠ 0) (σ : ℝ) (q : OSFourSpace) :
    ¬ ∀ᵐ x ∂cellVolume D.basis, band σ (D.mom k) q x = 0 := by
  intro h
  exact (Complex.ofReal_ne_zero.mpr (transverse_pos σ q (D.mom k)).ne')
    (separate_signs D k hk _ _ h)

end UV.RelativeSpectrum