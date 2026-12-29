import UV.HeatLinkContactBounds
import UV.CriticalWilsonHop

/-! Identify the scaled, arbitrarily marked source with the chiral trace-restored determinant, including all lifted chords at order zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
open UV.CriticalWilson UV.CellSpectrum UV.HeatLinkDeterminant
variable (D : ChordFrame) {σ : ℝ} (hs : 0 < σ) (m e : ℝ)
variable (S : List (Connection D.basis)) (F B : Connection D.basis)

def source (S : List (Connection D.basis)) (F : Connection D.basis) :
    HSKernel (HalfIndex ⊕ HalfIndex) :=
  (m:ℂ)⁻¹ • matrix hs e (blockBasis D) S F

theorem source_next :
    diff (source D hs m e S) B = source D hs m e (B::S) ∧ Along (source D hs m e S) B := by
  apply identifies
  intro x t
  obtain ⟨q,a⟩ := matrix_next hs e S B (blockBasis D)
  have u := a x t
  rw [q] at u
  exact u.const_smul (m:ℂ)⁻¹

theorem source_zero : source D hs m e [] F = (hop D hs F.toField m 0 e).2 := by
  ext ⟨i,j⟩ : 2
  change (m:ℂ)⁻¹ * matrixEntry (matrix hs e (blockBasis D) [] F) i j =
    matrixEntry (jetTable D.basis hs F.toField (blockBasis D) m 0 e).2 i j
  rw [agreement,Contact.actual,table_read,inner_smul_right]

theorem source_skew (i j : HalfIndex ⊕ HalfIndex) :
    matrixEntry (source D hs m e [] F) i j =
      -conj (matrixEntry (source D hs m e [] F) j i) := by
  rw [source_zero]
  exact (chiral D hs F.toField m F.periodic).skew e i j

def weight (F : Connection D.basis) := scalarDet D hs F.toField m e

theorem positive : 1 ≤ weight D hs m e F := by
  let K := chiralKernel false D.basis hs e m F.ha
  let d := spinBasis D 2
  exact (chiral_vacuum_bounds _ (SlabKernel.operator_square_columns (chiralVolume D.basis)
    K d)).2.1

theorem determinant_eq :
    hsDet (source D hs m e [] F) = (weight D hs m e F:ℂ) := by
  rw [source_zero,weight,scalarDet_eq D hs F.toField m F.smooth F.periodic e,restoredHS]
  change _ = Complex.exp 0 * _
  rw [Complex.exp_zero,one_mul]

theorem source_bound :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {σ : ℝ} (hs : 0<σ), σ≤1 → ∀ e
      (S : List (Connection D.basis)) (F : Connection D.basis),
      ‖source D hs m e S F‖ ≤ L*price (S.length+1)*scale e S*σ^S.length/σ^3 := by
  obtain ⟨C,n,c⟩ := matrix_size D
  refine ⟨‖(m:ℂ)⁻¹‖ * C,by positivity,?_⟩
  intro σ hs h1 e S F
  rw [source,norm_smul]
  apply (mul_le_mul_of_nonneg_left (c hs h1 e S F) (norm_nonneg _)).trans_eq
  rw [amount]
  ring


end UV.SlabPhoton.Contact
