import UV.OpticalEndpointSourceApplication
import UV.MovingGaussReductionTheorem

/-! The longitudinal character at positive radius is evaluated with the very same constitutive length as the optical spinor. The angular character is unaltered by the electric gauge transformation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock UV.OmegaPolarization UV.FermionWick UV.MovingGauss
variable {L R : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]

abbrev PositiveRadius := Ioi (0:ℝ)

def sampleRadius (r : PositiveRadius) := M.constitutive.width r.1
theorem radius_pos (r : PositiveRadius) : 0<M.sampleRadius r :=
  M.constitutive.width_pos r.property

variable {C : Type} [MeasurableSpace C] (O : Occupied C)

theorem orbit_values (e : ℝ) (y : PositiveRadius × C) (ψ : boundedGauge→ℂ) :
    Gauss (O.gaussGenerator M.hd M.gap M.radius_pos e y) ψ ↔
      ∀ χ,ψ χ=MovingGauss.phase (O.orbitPhase M.δ M.sampleRadius e χ y)*ψ 0 :=
  O.gauss_solution M.hd M.gap M.radius_pos e y ψ

theorem transition_phase (p : M.History) (l : ℤ) {t : ℝ} (ht : t∈Icc 0 M.T)
    (χ : boundedGauge) (e old field : ℝ) (x v : Spatial) (c : ℂ) :
    let a:=M.constitutive.aperture p.1 t
    MovingGauss.phase (e * (field + ∫ s in (0:ℝ)..1, poissonChordGradient M.δ χ.val a x v s)) *
        (M.shift l p t*c) =
      MovingGauss.phase (old + e*poissonReadout M.δ χ.val (x+v) a - e*poissonReadout M.δ χ.val x a) *
        (MovingGauss.phase (e*field)*(M.shift l p t*c)) * MovingGauss.phase (-old) :=
  pair_creation_phase M.hd M.gap (M.constitutive.width_pos (p.1.property t ht)) χ e old field x v _

end Model

end UV.OpticalMoment
