import UV.CompletionDiracArrowLocalCopies
import UV.OpticalEndpointSourceContact

/-! A finite jet is pulled from the same column and barred coordinates every time. The literal curvature path gives the Wilson bilinear and reversing an arrow takes the actual adjoint. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open Matrix UV.DiracArrow
namespace SourceArrow

variable {K : Type} [Fintype K] [DecidableEq K]

structure Jet (K : Type) where
  out : Matrix (Fin 4) K ℂ
  input : Matrix (Fin 4) K ℂ
  link : ℂ
  V : Matrix (Fin 4) (Fin 4) ℂ

namespace Jet

def kernel (a : Jet K) := a.outᴴ * (a.link • a.V) * a.input

def density (a : Jet K) : OwnerAlgebra K :=
  scalarArrowCopy a.link a.V
    (fun i=>∑ j,star (a.out i j) • barVector K j)
    (fun i=>∑ j,a.input i j • columnVector K j)

theorem density_eq (a : Jet K) : a.density=quadraticAction K a.kernel := by
  rw [density,scalar_arrow_copy_eq]
  change _ = mixedBilinear (a.outᴴ * (a.link • a.V) * a.input) (barVector K) (columnVector K)
  rw [mixed_bilinear_right_mul,mixed_bilinear_left_mul]
  rfl

def reverse (a : Jet K) : Jet K :=
  ⟨a.input,a.out,conj a.link,a.Vᴴ⟩

omit [Fintype K] [DecidableEq K] in
theorem reversed (a : Jet K) : a.reverse.kernel=a.kernelᴴ := by
  simp only [kernel,reverse,conjTranspose_mul,conjTranspose_smul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rfl

theorem reversed_density (a : Jet K) : a.reverse.density=ownerAdjoint K a.density := by
  rw [density_eq,density_eq,owner_adjoint_quadratic_action,reversed]

theorem real_pair (a : Jet K) : ownerRealPart K a.density =
    (1/2:ℂ) • (a.density+a.reverse.density) := by rw [ownerRealPart,reversed_density]

end Jet
end SourceArrow

end UV.OpticalMoment
