import UV.ZeroMassIdentity
import UV.ContinueRelativeSpectralMoment
import UV.ContinueOSResolvent

/-! An explicit fixed positive Clifford eigenspinor. The zeroth
coordinate is intrinsic to the chosen Euclidean sector plane. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.ContinueRelativeSpectralMoment

def axis (w : ℝ) := w • (osAxis 0).val

def restSpin : Fin 4 → ℂ :=
  ![((Real.sqrt 2 / 2 : ℝ) : ℂ),0,((Real.sqrt 2 / 2 : ℝ) : ℂ),0]

theorem norm_axis (w : ℝ) : ‖axis w‖ = |w| := by
  rw [axis,norm_smul,(osAxis 0).property,mul_one,Real.norm_eq_abs]

theorem rest_unit : ∑ i, ‖restSpin i‖^2 = 1 := by
  simp [Fin.sum_univ_four,restSpin,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem rest_ne : restSpin ≠ 0 := by
  intro h
  have ht := rest_unit
  simp [h] at ht

theorem rest_positive : euclideanGamma 0 *ᵥ restSpin = restSpin := by
  ext i
  fin_cases i <;> simp [euclideanGamma,restSpin,mulVec,dotProduct,Fin.sum_univ_four]

theorem rest_symbol (m w : ℝ) :
    freeDiracSymbol m (axis w) *ᵥ restSpin =
      ((w:ℂ)*Complex.I+(m:ℂ)) • restSpin := by
  have he : diracSlash (osAxis 0).val = euclideanGamma 0 := diracSlash_single 0
  rw [freeDiracSymbol,axis,diracSlash_real_smul,he,add_mulVec,smul_mulVec,smul_mulVec,
    smul_mulVec,rest_positive,one_mulVec,smul_smul,mul_comm,add_smul]

theorem rest_denominator {m : ℝ} (hm : 0 < m) (w : ℝ) :
    (w:ℂ)*Complex.I+(m:ℂ) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp at he
  exact hm.ne' he

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (d : HilbertBasis (Fin 4 × I) ℂ H) (p : I → DiracMomentum) (k : I)

theorem vector_unit : ‖vector d k restSpin‖ = 1 := by
  have h := (vector_norm d k restSpin).trans rest_unit
  nlinarith [norm_nonneg (vector d k restSpin)]

theorem free_rest [CompleteSpace H] {m w : ℝ} (hm : 0 < m) (hp : p k = axis w) :
    free hm d p (vector d k restSpin) =
      UV.ContinueRelativeSpectralMoment.kernel w m • vector d k restSpin :=
  free_eigen hm d p k restSpin (rest_denominator hm w) (by rw [hp,rest_symbol])

end UV.RelativeSpectrum