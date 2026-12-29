import UV.ZeroKuboRooted

/-! Charge conjugation in the actual four-component representation. Complex conjugation of the slash is implemented by a signed reversal of the spin labels. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open Periodic FiniteHop Matrix
namespace Charge


def sign (i:Fin 4):ℂ:=![1,-1,1,-1] i
theorem square (i:Fin 4):sign i*sign i=1:=by fin_cases i <;> norm_num [sign]

set_option maxRecDepth 2000 in
theorem slash (v:V) (i j:Fin 4):
    conj (diracSlash v i j)=sign i*diracSlash v (Fin.rev i) (Fin.rev j)*sign j:=by
  fin_cases i <;> fin_cases j <;>
    simp [sign,diracSlash,euclideanGamma,Fin.sum_univ_succ,Fin.rev] <;> ring

theorem kernel (a:ℝ) (v:V) (i j:Fin 4):
    conj (spinKernel a v i j)=sign i*spinKernel a v (Fin.rev i) (Fin.rev j)*sign j:=by
  simp only [spinKernel,smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,slash]
  ring

end Charge
end UV.HeatBulk
