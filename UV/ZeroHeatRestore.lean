import UV.ZeroHeatSmooth
import UV.ZeroHeatDeterminant

/-! Ordinary and Hilbert-Schmidt presentations have the same value on
the chiral basis. All finite partial traces vanish identically. -/

noncomputable section
open Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks UV.HeatLinkDeterminant
open UV.WilsonCharge UV.BoundedHop UV.ExpandedFredholm
open scoped ComplexInnerProductSpace Topology ContDiff
namespace UV.CellSpectrum

set_option maxHeartbeats 1500000

theorem det_table_eq {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [DecidableEq I] [DecidableEq J]
    (d : HilbertBasis I ℂ H) (v u : J → H)
    (hs : Summable (fun j => ‖v j‖ * ‖u j‖))
    (a : TraceKernel I) (h0 : a.1 = 0)
    (ht : ∀ i j, matrixEntry a.2 i j = -⟪d i,nuclearOperator v u (d j)⟫)
    (hd : ∀ i, matrixEntry a.2 i i = 0) :
    restoredHS a = schurNuclearDet v u := by
  rw [restoredHS,h0,Complex.exp_zero,one_mul]
  have h := nuclear_basis_section_det_tendsto d v u hs
  apply tendsto_nhds_unique (hs_det_limit a.2)
  apply h.congr
  intro s
  have htr : (hsSection s a.2).trace = 0 := by
    simp [Matrix.trace,Matrix.diag,hsSection,fourierSection,hd]
  rw [regularizedDet,htr,neg_zero,Complex.exp_zero,mul_one,sub_eq_add_neg]
  have he : hsSection s a.2 = -nuclearBasisSection d s (nuclearOperator v u) := by
    ext i j
    exact ht i j
  rw [he]

variable (D : ChordFrame) {σ : ℝ} (hs : 0 < σ) (F : UV.BoundedHop.Field) (m : ℝ)

def scalarDet (e : ℝ) :=
  chiralVacuum (fun i => hopping false D.basis hs e m F.ha (spinBasis D 2 i))

theorem scalarDet_eq (ha : ContDiff ℝ ∞ F.A) (hp : LatticePeriodic D.basis F.A) (e : ℝ) :
    (scalarDet D hs F m e : ℂ) =
      restoredHS (jetTable D.basis hs F (blockBasis D) m 0 e) := by
  obtain ⟨hn,he,hh⟩ := full_determinant D hs e m ha hp
  change (chiralVacuum (fun i => hopping false D.basis hs e m ha.continuous
    (spinBasis D 2 i)) : ℂ) = _
  rw [← hh]
  symm
  have ht (i j) : matrixEntry (jetTable D.basis hs F (blockBasis D) m 0 e).2 i j =
      -⟪blockBasis D i,minusHop D hs e m F.ha (blockBasis D j)⟫ := by
    rw [table_read,minusHop,ContinuousLinearMap.neg_apply,inner_neg_right,
      neg_neg,ContinuousLinearMap.smul_apply]
  apply det_table_eq (blockBasis D) _ _ hn _ rfl
  · intro i j
    rw [he]
    exact ht i j
  · intro i
    rw [ht, full_blocks D hs e m F.ha hp]
    cases i <;> rfl

theorem scalarDet_smooth (ha : ContDiff ℝ ∞ F.A) (hp : LatticePeriodic D.basis F.A) :
    ContDiff ℝ ∞ (fun e => (scalarDet D hs F m e : ℂ)) := by
  simp_rw [scalarDet_eq D hs F m ha hp]
  exact (smooth_restored_weight (table_smooth D.basis hs F (blockBasis D) m).1).1

theorem scalarDet_jet (ha : ContDiff ℝ ∞ F.A) (hp : LatticePeriodic D.basis F.A)
    (n : ℕ) (e : ℝ) :
    ‖iteratedDeriv n (fun t => (scalarDet D hs F m t : ℂ)) e‖ ≤
      responseConstant (tableCost D.basis hs m 0) n *
        markScale (fun k => tableCost D.basis hs m k * F.M ^ k) n ^ n := by
  obtain ⟨hd,hj⟩ := table_smooth D.basis hs F (blockBasis D) m
  have H (k : ℕ) : ‖iteratedDeriv k (jetTable D.basis hs F (blockBasis D) m 0) e‖ ≤
      tableCost D.basis hs m k * F.M^k := by
    rw [hj]
    exact table_jet_bound D.basis hs F (blockBasis D) m k e
  simp_rw [scalarDet_eq D hs F m ha hp]
  simpa only [pow_zero,mul_one] using (real_charge_cauchy_bound hd e n H).2

end UV.CellSpectrum