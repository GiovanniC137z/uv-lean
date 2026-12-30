import UV.CriticalWilsonMass
import UV.WilsonChargeOpenJets
import UV.WilsonChargeDetDerivative
import UV.WilsonChargeDetLower
import UV.ZeroSkewSections

/-! Full Hilbert–Schmidt tables, their adjoints and their realization as bounded operators. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


abbrev H (I : Type) := ℓ²(I,ℂ)
abbrev Op (I : Type) := (H I →L[ℂ] H I)
abbrev op : HSKernel I →L[ℂ] Op I := chargeMatrixAction I

open private matrix_operator_ext from UV.WilsonChargeOpenJets
open private norm_sq_tsum from UV.WilsonChargeHSOperator

theorem entry (a : HSKernel I) (i j : I) :
    ⟪modeBasis I i, op a (modeBasis I j)⟫ = a (i,j) :=
  full_matrix_entry (matrixEntry a) (matrix_entry_square a) i j

theorem identify {a : HSKernel I} {T : Op I}
    (h : ∀ i j, ⟪modeBasis I i,T (modeBasis I j)⟫ = a (i,j)) : op a = T :=
  matrix_operator_ext fun i j => (entry a i j).trans (h i j).symm

theorem injective : Function.Injective (op (I:=I)) := by
  intro a b h
  ext ⟨i,j⟩
  rw [←entry,←entry,h]

def dagger (a : HSKernel I) : HSKernel I :=
  ⟨fun p => conj (a p.swap), memℓp_gen (by
    simpa [matrixEntry,Function.comp_def] using
      (Equiv.prodComm I I).summable_iff.mpr (matrix_entry_square a))⟩

theorem dagger_op (a : HSKernel I) : op (dagger a) = (op a).adjoint := by
  apply identify
  intro i j
  rw [ContinuousLinearMap.adjoint_inner_right,←inner_conj_symm,entry]
  rfl

theorem dagger_norm (a : HSKernel I) : ‖dagger a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←norm_sq_tsum,←norm_sq_tsum]
  simpa [dagger] using (Equiv.prodComm I I).tsum_eq (fun p => ‖a p‖^2)

theorem columns (a : HSKernel I) :
    HasSum (fun j => ‖op a (modeBasis I j)‖^2) (‖a‖^2) := by
  apply (mass_total a).congr_fun
  intro j
  have e (i : I) : op a (modeBasis I j) i = a (i,j) := by
    have d := entry a i j
    rwa [←(modeBasis I).repr_apply_apply] at d
  simp only [←norm_sq_tsum,e,mass,matrixEntry]


end UV.CriticalWilson.LogDeficit
