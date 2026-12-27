import UV.ZeroShiftedBlock
import UV.ZeroPhysicalShell

/-! Moving the spin structure by a reciprocal vector is exactly
reindexing the diagonal. This is the link from the signed winding
sector to the periodic trace theorem. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology ContDiff
namespace UV.RelativeSpectrum.Twist

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable (D : ChordFrame) {σ : ℝ} (hs : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
  {A : V → V} (ha : Continuous A)

open UV.RelativeSoft.Chord

theorem diagonal_entry (k : TorusMode) (i j : Fin 4) :
    ⟪spinBasis D 4 (i,k),twistedHop D a hs.1 e ha (spinBasis D 4 (j,k))⟫ =
      ∫ x, ((Real.sqrt (cellSize D.basis))⁻¹ : ℝ)^2 •
        fourierMark 0 σ e A x (D.mom k+a) i j ∂cellVolume D.basis := by
  rw [spin_basis_vector D (i,k),inject_inner,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cell_basis_wave D k, shifted_column D a hs.1 e ha k i j] with x hx hy
  dsimp only
  rw [hx,hy,RCLike.inner_apply,normalizedWave,Complex.real_smul,
    Complex.ofReal_pow,map_mul,Complex.conj_ofReal]
  have h : phase (D.mom k) x * conj (phase (D.mom k) x) = 1 := by
    rw [Complex.mul_conj,←Complex.sq_norm,phase_norm]
    norm_num
  linear_combination (((Real.sqrt (cellSize D.basis))⁻¹:ℝ):ℂ)^2 *
    fourierMark 0 σ e A x (D.mom k+a) i j * h

theorem diagonal_reindex (k l : TorusMode) :
    block D hs (a-D.mom l) e ha (k+l) (k+l) = block D hs a e ha k k := by
  ext i j
  rw [block_entry,block_entry,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    inner_sub_right,inner_sub_right]
  simp only [diagonal_entry D hs,FlatPhoton.momentum_add,
    show D.mom k+D.mom l+(a-D.mom l)=D.mom k+a by abel]

end UV.RelativeSpectrum.Twist