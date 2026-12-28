import UV.OpticalEndpointInfiniteSpatialWave

/-! A transverse soft test loses exactly the unmeasured constant at the root. Splitting the phase yields one bounded time-depth coefficient and one spatial unit-direction insertion. The instantaneous line uses the actual moving primitive. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open ContinuousLoop

def plainT (r t : ℝ) (k : Spatial) (ν : ℝ) :=
  measured (M.width r) ‖k‖ t ν*(twoBandFrequencyBound ‖k‖ ν:ℂ)

def rootedWave (r t : ℝ) (k : Spatial) (ν : ℝ) (x d : Spatial) :=
  (M.plainT r t k ν)*phase k (x+d)-(twoBandFrequencyBound ‖k‖ ν:ℂ)*phase k x

theorem read_transverse (s : Bool) (p : M.Path) (t : ℝ) {k : Spatial} (hk : k≠0) (ν : ℝ) :
    M.markedRead s true p t k ν=
    (gain s ‖k‖ ν:ℂ)*M.plainT (p.val t) t k ν := by
  rw [markedRead,if_neg hk,if_pos rfl,plainT,measured]
  push_cast
  ring

theorem low_root (p : M.Path) (t : ℝ) {k : Spatial} (hk : k≠0) (b : ‖k‖≤1)
    (ν : ℝ) (x d : Spatial) :
    M.rootedWave (p.val t) t k ν x d=M.markedRead false true p t k ν*
      (correction (M.width (p.val t)) ‖k‖ t ν*phase k x+
        (fraction ‖k‖ ν:ℂ)*shiftMark k x d) := by
  have g : (gain false ‖k‖ ν:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((norm_pos_iff.mpr hk).trans_le (soft_k b ν)).ne'
  have z:=measured_ne (M.width (p.val t)) ‖k‖ t ν
  rw [rootedWave,read_transverse _ _ _ _ hk,plainT,correction,fraction,Complex.ofReal_div,
    sub_eq_iff_eq_add.mp (phase_difference k x d)]
  field_simp
  ring

theorem unchanged_transverse (s : Bool) (p : M.Path) (t : ℝ) {k : Spatial} (hk : k≠0)
    (b : s=true ∨ 1<‖k‖) (ν : ℝ) :
    M.markedRead s true p t k ν=M.plainT (p.val t) t k ν := by
  rw [M.read_transverse _ _ _ hk,gain,if_pos b,Complex.ofReal_one,one_mul]

def plainS (p : M.Path) (t : ℝ) (k : Spatial) (ν : ℝ) :=
  ((‖k‖⁻¹:ℝ):ℂ)*scalarEnd (M.aperture p) 0 t ν k

theorem low_scalar (p : M.Path) (t : ℝ) {k : Spatial} (hk : k≠0) (b : ‖k‖≤1)
    (ν : ℝ) (x d : Spatial) :
    M.plainS p t k ν*(phase k (x+d)-phase k x)=
      M.markedRead false false p t k ν*shiftMark k x d := by
  have z := norm_ne_zero_iff.mpr hk
  rw [phase_difference,plainS,markedRead,if_neg hk,if_neg Bool.false_ne_true,
    scalarGain,if_neg (by simp [b.not_gt]),div_self z]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr z]

theorem unchanged_scalar (s : Bool) (p : M.Path) (t : ℝ) {k : Spatial} (hk : k≠0)
    (b : s=true ∨ 1<‖k‖) (ν : ℝ) :
    M.markedRead s false p t k ν=M.plainS p t k ν := by
  rw [markedRead,if_neg hk,if_neg Bool.false_ne_true,scalarGain,if_pos b,one_div,plainS]

end Model

end UV.OpticalMoment
