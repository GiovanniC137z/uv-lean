import UV.PhotonLimitSpaceLimit
import UV.PhotonLimitReverse

/-! Translation acts by a real two-dimensional rotation on the bare quadratures, including the unmeasured components. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
variable (S:Cell)

open Space
theorem apply_rotate (y:Spatial) (v:Input) (i:Key):
    S.rotateProbe y v i=rotate (Space.phase S.R y) v i:=rfl

theorem rotary (y:Spatial) (k:Mode) (j:Fin 3) (t:ℝ):
    S.rotateProbe y (S.tap k (true,j) t)=
      (Vacuum.harmonic S.R k y).re • S.tap k (true,j) t+
      (Vacuum.harmonic S.R k y).im • S.tap k (false,j) t:=by
  ext ⟨l,⟨b,r⟩,n⟩
  rw [apply_rotate]
  by_cases e:l=k
  · subst l
    cases b <;> simp [rotate,component,Space.phase,tap,place_apply,aerial,ray]
  cases b <;> simp [rotate,component,tap,place_apply,aerial,e]

theorem turn_add (x y:Spatial) (v:Input):
    S.rotateProbe x (S.rotateProbe y v)=S.rotateProbe (x+y) v:=by
  ext ⟨l,⟨b,r⟩,n⟩
  cases b <;> simp only [apply_rotate,rotate,component,Space.phase,harmonic_add,
    Complex.mul_re,Complex.mul_im,Bool.false_eq_true,if_false,if_true] <;> ring

theorem turn_zero (v:Input):S.rotateProbe 0 v=v:=by
  ext ⟨l,⟨b,r⟩,n⟩
  cases b <;> simp [apply_rotate,rotate,component,Space.phase,Vacuum.harmonic,spatialWave]


end Cell
end UV.PhotonLimit
