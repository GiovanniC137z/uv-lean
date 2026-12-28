import UV.ZeroKuboStepOperator

/-! Sylvester's identity converts arbitrary cell masses, including zero, into symmetric square-root weights without an inverse. Vanishing chiral diagonal restores the ordinary determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


open Matrix UV.WilsonCharge UV.CellSpectrum
variable {X I J : Type} [MeasurableSpace X] [Fintype I] [DecidableEq I]
    (μ : Measure X) [IsFiniteMeasure μ] (q : Labelling X I)
    (M : Matrix I I ℂ) (m : ℝ) (r : I → ℝ)

def weightedData : Matrix I I ℂ :=
  Matrix.of fun i j => (r i:ℂ)*(r j:ℂ)*(m:ℂ)⁻¹*M i j

theorem determinant_mass (hr : ∀ i,r i^2=weight μ q i) :
    schurNuclearDet (sensor μ q) (column μ q M m) =
      (1+weightedData M m r).det := by
  let C := diagonal (fun i => (r i:ℂ))
  let B := Matrix.of (fun i j => (r i:ℂ)*(m:ℂ)⁻¹*M i j)
  have h : weightedData M m r=B*C := by
    ext i j
    simp only [B,C,weightedData,of_apply,mul_diagonal]
    ring
  rw [h,det_one_add_mul_comm,schur_det_principal_minors,schurNuclearDet,tsum_fintype]
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.submatrix_apply,column,packet_read,C,B,diagonal_mul,of_apply,←hr,
    Complex.ofReal_pow]
  ring

variable [DecidableEq J] (d : HilbertBasis J ℂ (Lp ℂ 2 μ))
def traceData (K : SlabKernel.Bounded X) : TraceKernel J :=
  (0,(m:ℂ)⁻¹ • table μ d K)

omit [DecidableEq J] in
theorem trace_entry (K : SlabKernel.Bounded X) (i j : J) :
    matrixEntry (traceData μ m d K).2 i j =
      (m:ℂ)⁻¹ * ⟪d i,SlabKernel.operator μ K (d j)⟫ := rfl

theorem determinant_step (hr : ∀ i,r i^2=weight μ q i)
    (K : SlabKernel.Bounded X) (hv : ∀ x y,K.val x y=M (q.site x) (q.site y))
    (hd : ∀ i,⟪d i,SlabKernel.operator μ K (d i)⟫ = 0) :
    restoredHS (traceData μ m d K) = (1+weightedData M m r).det := by
  rw [←determinant_mass μ q M m r hr]
  apply det_table_eq d _ _ (summable_of_finite_support (Set.toFinite _)) _ rfl
  · intro i j
    rw [trace_entry,step_action μ q K M hv,inner_smul_right,neg_mul,neg_neg]
  intro i
  rw [trace_entry,hd,mul_zero]

end UV.SlabPhoton.Cells
