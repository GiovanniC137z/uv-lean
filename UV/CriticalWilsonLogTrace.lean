import UV.CriticalWilsonLogColumns

/-! Identify the absolutely convergent two-table trace with the Hilbert–Schmidt pairing and the diagonal sum of the product. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


def tr (a b : HSKernel I) : ℂ := ⟪dagger a,b⟫

theorem tr_bound (a b : HSKernel I) : ‖tr a b‖ ≤ ‖a‖*‖b‖ := by
  apply (norm_inner_le_norm (dagger a) b).trans_eq
  rw [dagger_norm]

theorem tr_entries (a b : HSKernel I) :
    HasSum (fun p : I × I => a p * b p.swap) (tr a b) := by
  rw [← (Equiv.prodComm I I).hasSum_iff]
  apply (lp.hasSum_inner (𝕜:=ℂ) (dagger a) b).congr_fun
  intro p
  simp [dagger,RCLike.inner_apply,mul_comm]

theorem product_entries (a b : HSKernel I) (i j : I) :
    HasSum (fun k => a (i,k)*b (k,j)) ⟪modeBasis I i,(op a * op b) (modeBasis I j)⟫ := by
  have z := (modeBasis I).hasSum_inner_mul_inner ((op a).adjoint (modeBasis I i))
    (op b (modeBasis I j))
  simpa only [ContinuousLinearMap.adjoint_inner_left,entry,ContinuousLinearMap.mul_apply] using z

theorem tr_diagonal (a b : HSKernel I) :
    HasSum (fun j => ⟪modeBasis I j,(op a * op b) (modeBasis I j)⟫) (tr a b) := by
  have h := tr_entries a b
  have d := h.summable.prod
  have p : HasSum (fun j => ∑' i, a (j,i)*b (i,j)) (tr a b) :=
    d.hasSum_iff.mpr (h.summable.tsum_prod.symm.trans h.tsum_eq)
  exact p.congr_fun (fun j => (product_entries a b j j).tsum_eq.symm)

theorem tr_ext {a b c d : HSKernel I} (h : op a * op b = op c * op d) :
    tr a b = tr c d := by
  have s := tr_diagonal a b
  rw [h] at s
  exact s.unique (tr_diagonal c d)

theorem tr_comm (a b : HSKernel I) : tr a b = tr b a := by
  have d := (Equiv.prodComm I I).hasSum_iff.mpr (tr_entries b a)
  exact (tr_entries a b).unique (d.congr_fun (fun p => by simp [mul_comm]))


end UV.CriticalWilson.LogDeficit
