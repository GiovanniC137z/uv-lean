import UV.OpticalEndpointRotorPacket
import UV.OpticalEndpointBulkVacuum

/-! A transverse derivative with zero spatial kick. Its mark is a free-end interval transform, independent of the radial depth. Scalar and nonzero transverse oscillators exclude this site. -/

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

open Rotor UV.FixedShell
variable {V : ℝ} (hV : 0<V)

def harmonicTip := Tip.moving (M.harmonic_packet hV).choose 1
theorem harmonic_degree : multiplicity (M.harmonicTip hV)=1 := rfl

def harmonicRead (V : ℝ) (e : Bool) (t : ℝ) (z : Beam) :=
  (wall z.2:ℂ)*(if e then conj (M.harmonic V 0 t z.1) else M.harmonic V 0 t z.1)

theorem harmonic_restore (w e : Bool) (p : M.Path) (t : ℝ) (z : Beam) :
    (sqrt (M.T/V):ℂ)*M.physicalEnd w e p t z (M.harmonicTip hV)=M.harmonicRead V e t z := by
  have a:= (M.harmonic_packet hV).choose_spec (p.val t) t z.1
  have b : M.harmonic V (p.val t) t z.1=M.harmonic V 0 t z.1:=rfl
  rw [b] at a
  cases e <;>
    simp only [harmonicTip,physicalEnd,lineFactor,boundaryPower,pow_zero,one_mul,wideRead,ratioAt,
      Complex.ofReal_one,vertical,oriented,readField,harmonicRead,Bool.false_eq_true,if_false,if_true]
  · rw [mul_left_comm,a]
  · have c:=congrArg (starRingEnd ℂ) a
    rw [map_mul,Complex.conj_ofReal] at c
    rw [mul_left_comm,c]

theorem harmonic_pair (w : Bool) (p : M.Path) (i j : Fin 3)
    {s t : ℝ} (hs : s∈Icc 0 M.T) (ht : t∈Icc 0 M.T) (z : Photon) :
    let R:=fun e t=>(sqrt (M.T/V):ℂ)*M.physicalEnd w e p t (z,0) (M.harmonicTip hV)
    (if i=j then R false s*R true t else 0)=
      if z.1=0 then omegaRotorLine i j V s t z.2 else 0 := by
  dsimp only
  rw [M.harmonic_restore hV,M.harmonic_restore hV]
  by_cases k : z.1=0
  · simpa [harmonicRead,harmonic,M.clip_self hs,M.clip_self ht,k,wall] using
      Rotor.contract hV i j s t z.2
  simp [harmonicRead,harmonic,k]

theorem missing_oscillator (p : M.Path) (t ν : ℝ) :
    M.halfG p t (0,ν)=0 ∧ M.lineT (0,ν)=0 := by simp [halfG,lineT]

def rotorLeg {X : Type} [MeasurableSpace X] (i : Fin 3) : Leg X where
  kind:=.transverse
  mode _:=0
  measurable:=measurable_const
  momentum _:=0
  direction _:=⟨EuclideanSpace.single i 1,by simp⟩
  aligned:=by simp
  transverse:=by simp
  freq _:=0
  freq_meas:=measurable_const
  fraction _:=0
  fraction_meas:=measurable_const
  inside _:=⟨le_rfl,zero_le_one⟩

theorem harmonic_axis {X : Type} [MeasurableSpace X] (i : Fin 3) (x : X) :
    kick (rotorLeg (X:=X) i) x=0 ∧ ((rotorLeg (X:=X) i).direction ((rotorLeg (X:=X) i).mode x)).val=
      EuclideanSpace.single i 1 := ⟨rfl,rfl⟩

end Model

end UV.OpticalMoment
