import UV.OpticalEndpointGapChart
import UV.MovingAngularNovClosure

/-! A flat sector can include many orbits. An untwisted module keeps only the cosets that miss zero by a uniform positive gap. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

structure BundleGap where
  offset:ℝ
  jump:ℤ
  lower:ℝ
  pos:0<lower

namespace BundleGap
variable (D:BundleGap)
def freq (k:ℤ) := D.offset+(k:ℝ)
def admissible (k:ℤ) := ∀ d:ℤ,D.lower≤|D.freq k+(D.jump:ℝ)*(d:ℝ)|
abbrev Sector := {k:ℤ // D.admissible k}

theorem freq_add (k d:ℤ) : D.freq (k+D.jump*d)=D.freq k+(D.jump:ℝ)*(d:ℝ) := by
  simp only [freq,Int.cast_add,Int.cast_mul,add_assoc]

def moved (k:D.Sector) (d:ℤ) : D.Sector :=
  ⟨k.val+D.jump*d,fun n=>by
    rw [D.freq_add,add_assoc,←mul_add,←Int.cast_add]
    exact k.property (d+n)⟩
def translate (d:ℤ) : D.Sector ≃ D.Sector where
  toFun k:=D.moved k d
  invFun k:=D.moved k (-d)
  left_inv k:=Subtype.ext (by dsimp [moved];ring)
  right_inv k:=Subtype.ext (by dsimp [moved];ring)

theorem translate_id (k:D.Sector) : D.translate 0 k=k :=
  Subtype.ext (by simp [translate,moved])

theorem transfer_add (k:D.Sector) (d e:ℤ) : D.translate e (D.translate d k)=D.translate (d+e) k :=
  Subtype.ext (by dsimp [translate,moved];ring)
theorem transfer_label (k:D.Sector) (d:ℤ) :
    D.freq (D.translate d k).val=D.freq k.val+(D.jump:ℝ)*(d:ℝ) := D.freq_add k.val d
theorem transfer_gap (k:D.Sector) (d:ℤ) : D.lower≤|D.freq (D.translate d k).val| :=
  (k.property d).trans_eq (congrArg abs (D.transfer_label k d).symm)
end BundleGap

end UV.OpticalMoment
