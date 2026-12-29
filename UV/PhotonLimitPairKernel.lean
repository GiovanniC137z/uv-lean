import UV.PhotonLimitAllPositive

/-! A linear change of tests preserves coordinate measurability. Products of characters read the difference of the two transformed fields. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]
variable [Module ℝ F] [TopologicalSpace F]


variable {U:Type} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
open SlabPhoton.Vacuum
namespace State
variable {D:Law}
variable (R:State D F)
def pull (T:U→L[ℝ] F):State D U where
  z ω:=(R.z ω:F→L[ℝ] ℝ).comp T
  measurable f:=R.measurable (T f)

theorem character_pair (x y:ℝ):character x*conj (character y)=character (x-y):=by
  simp only [character,←Complex.exp_conj,←Complex.exp_add,map_mul,Complex.conj_ofReal,
    Complex.conj_I,Complex.ofReal_sub]
  congr 1
  ring

variable {R} {X:F→D.H}
theorem Reads.kernel (r:R.Reads X) (L M:U→L[ℝ] F) (f g:U):
    (∫ ω,(R.pull L).atSample (coordinate f) ω*conj ((R.pull M).atSample (coordinate g) ω) ∂D.μ)=
      D.weyl (X (L f)-X (M g)):=by
  apply integral_congr_ae
  filter_upwards [r (L f),r (M g),Lp.coeFn_sub (X (L f)) (X (M g))] with ω a b e
  change character (R.z ω (L f))*conj (character (R.z ω (M g)))=character ((X (L f)-X (M g)) ω)
  rw [character_pair,e,Pi.sub_apply,←a,←b]
end State

end Testing
end UV.PhotonLimit
