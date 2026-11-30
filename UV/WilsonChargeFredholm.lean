import UV.WilsonChargeHSOperator
import UV.WilsonChargePartition
import UV.WilsonSoftFredholm

/-! Fredholm identification for an arbitrary mode-mixing background on
the original compact Wilson chart, including the physical coefficient. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter MeasureTheory UV.SectorPlane UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology

variable {I : Type*} [DecidableEq I] (A : I→I→ℂ) (hs : Summable (fun q : I×I => ‖A q.1 q.2‖^2))

/-- The ordinary Fredholm series of the nuclear correction to the
identity on the infinite Fourier-spin Hilbert space. -/
def fredholmWeight :=
  let T := -fullMatrixOperator A hs
  schurNuclearDet (fun i => T.adjoint (modeBasis I i)) (WilsonSoft.correctionColumn (modeBasis I) T)

omit [DecidableEq I] in
/-- The matrix used by the Fredholm series is the matrix of the actual
operator (I+A) exp(−A). Its two factors have a summable nuclear budget. -/
theorem full_corrected_factors :
    let b := modeBasis I
    let T := -fullMatrixOperator A hs
    Summable (fun i => ‖T.adjoint (b i)‖*‖WilsonSoft.correctionColumn b T i‖) ∧
      ∀ i j, ⟪b i,((1-T)*NormedSpace.exp ℂ T) (b j)⟫ =
        ⟪b i,b j⟫-⟪T.adjoint (b i),WilsonSoft.correctionColumn b T j⟫ := by
  intro b T
  have h : Summable (fun i => ‖T (b i)‖^2) := by simpa [T,b] using full_matrix_hilbert_schmidt A hs
  exact ⟨WilsonSoft.corrected_nuclear_budget b T h,WilsonSoft.unrestricted_corrected_entry b T⟩

theorem full_fredholm_limit :
    Tendsto (sectionDet A) atTop (𝓝 (fredholmWeight A hs)) := by
  let b := modeBasis I
  let T := -fullMatrixOperator A hs
  have h : Summable (fun i => ‖T (b i)‖^2) := by simpa [T,b] using full_matrix_hilbert_schmidt A hs
  apply (WilsonSoft.unrestricted_corrected_fredholm b T h).congr
  intro s
  have eq : schurSection b s T = -(fourierSection A s) := by
    ext1 i j
    exact (inner_neg_right ..).trans (congrArg Neg.neg (full_matrix_entry A hs i j))
  rw [eq,sub_neg_eq_add,sectionDet,corrected_section_det]

abbrev FourierSpinSlot := Fin 4×TorusMode

def chargedKernel (m w g : ℝ) (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ) (i j : FourierSpinSlot) :=
  (g:ℂ)*sampleSection id m w h F i j

theorem measured_kernel_square {m w : ℝ} (hm : 0<m) (hw : 0≤w) (g : ℝ) (h : Fin 4→ℝ)
    (hh : ∀ j,1≤h j) (F : Fin 4→Bool→Torus→ℂ) (hF : ∀ j,Measurable (F j true))
    (unit : ∀ j x,‖F j true x‖=1)
    (rev : ∀ j x,F j false x=conj (F j true (x-wilsonAxisDisplacement j (h j)))) :
    Summable (fun q : FourierSpinSlot×FourierSpinSlot => ‖chargedKernel m w g h F q.1 q.2‖^2) := by
  obtain ⟨Y,hy,mom,reverse,lift_eq⟩ := bounded_phase_lift h F hF unit rev
  have hhA := (physical_infinite_square hm hw h hh hy mom reverse 1).1
  apply (hhA.mul_left (g^2)).congr
  intro q
  simp only [chargedKernel,←lift_eq,sample_section_mark id m w h hy mom 1,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- Equality with the manuscript's Fredholm determinant, retaining the
entire displaced first trace in the same geometry and photon sample. -/
theorem measured_fredholm_limit (m w g : ℝ) (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ)
    (hs : Summable (fun q : FourierSpinSlot×FourierSpinSlot => ‖chargedKernel m w g h F q.1 q.2‖^2)) :
    Tendsto (fun s => sampleWeight s m w g h F) atTop
      (𝓝 (Complex.exp ((g:ℂ)*wilsonFirstWeight m w h F)*fredholmWeight (chargedKernel m w g h F) hs)) :=
  (spin_section_limit _ (full_fredholm_limit _ hs)).const_mul _

end UV.WilsonCharge
