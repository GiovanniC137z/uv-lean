import UV.ZeroSpinShift
import UV.ZeroPlaneMatrix
import UV.ChordFinishLaw

/-! Fourier matrix of the shifted perturbation. The same constant
phase has to be subtracted in the reference term. Both kernels are
compared on the original physical cell. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology ContDiff
namespace UV.RelativeSpectrum.Twist

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable (D : ChordFrame) {σ : ℝ} (hs : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
  {A : V → V} (ha : Continuous A)

def block (l k : TorusMode) : DiracMatrix :=
  relativeFourierBlock D hs 1 (phaseField_cont a e ha) l k -
    relativeFourierBlock D hs 1 (phaseField_cont a 0 ha) l k

def divided (m : ℝ) (l k : TorusMode) :=
  block D hs a e ha l k * freeDiracPropagator m (D.mom k + a)

def spin (m : ℝ) (l k : RelativeSpinMode) :=
  divided D hs a e ha m l.2 k.2 l.1 k.1

theorem base_entry {B : V → V} (hb : Continuous B) (l k : TorusMode) (i j : Fin 4) :
    relativeFourierBlock D hs 1 ha l k i j =
      ⟪spinBasis D 4 (i,l),fullHop D.basis hs.1 1 ha (spinBasis D 4 (j,k))⟫ -
      ⟪spinBasis D 4 (i,l),fullHop D.basis hs.1 0 hb (spinBasis D 4 (j,k))⟫ := by
  rw [spin_basis_vector,spin_basis_vector,inject_inner,inject_inner]
  erw [full_component D hs.1 1 ha i j (cellBasis D k),
    full_component D hs.1 0 hb i j (cellBasis D k)]
  rw [relative_chord_fourier_entry,←inner_sub_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cell_basis_wave D l,
    Lp.coeFn_sub (scalarHop D hs.1 1 ha i j (cellBasis D k))
      (scalarHop D hs.1 0 hb i j (cellBasis D k)),
    column_read D hs.1 1 ha i j k,column_read D hs.1 0 hb i j k] with x hx hy h₁ h₀
  rw [hx,hy,Pi.sub_apply,h₁,h₀,RCLike.inner_apply,
    relative_chord_unfolded_column D hs.1 1 ha x k i j]
  simp only [liftedEntry,chordPhase,zero_mul]
  ring

theorem block_entry (l k : TorusMode) (i j : Fin 4) :
    block D hs a e ha l k i j =
      ⟪spinBasis D 4 (i,l), (twistedHop D a hs.1 e ha - twistedHop D a hs.1 0 ha)
        (spinBasis D 4 (j,k))⟫ := by
  rw [block,Matrix.sub_apply,base_entry D hs (phaseField_cont a e ha) ha,
    base_entry D hs (phaseField_cont a 0 ha) ha,
    sub_sub_sub_cancel_right,ContinuousLinearMap.sub_apply,inner_sub_right]
  rfl

end UV.RelativeSpectrum.Twist