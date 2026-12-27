import UV.HeatLinkOpenSource
import UV.ZeroProbeBorder
import UV.ZeroHeatRestore

/-! The full heat-link determinant and every finite minor, in physical
volume. The auxiliary finite probe slots are kept throughout every
Fourier exhaustion. -/

noncomputable section
open UV.SectorPlane UV.HeatLinkMarks UV.WilsonCharge UV.BoundedHop UV.RelativeSoft
open UV.FurtherCurvatureShell Matrix Filter
open scoped ComplexInnerProductSpace ComplexConjugate ContDiff Topology
namespace UV.CellSpectrum

set_option maxHeartbeats 1500000

variable (D : ChordFrame) {σ m : ℝ} (hs : 0 < σ) (F : UV.BoundedHop.Field)
  (ha : ContDiff ℝ ∞ F.A) (hp : LatticePeriodic D.basis F.A)

include hp in
theorem zero_diagonal (m e : ℝ) (i : WholeIndex) :
    matrixEntry (jetTable D.basis hs F (spinBasis D 4) m 0 e).2 i i = 0 := by
  obtain ⟨k,rfl⟩ := blockOrder.surjective i
  have h : spinBasis D 4 (blockOrder k) = blockBasis D k := by
    rw [block_vector,spin_basis_vector]
    rfl
  have hx : -⟪blockBasis D k,minusHop D hs e m F.ha (blockBasis D k)⟫ = 0 := by
    rw [full_blocks D hs e m F.ha hp]
    cases k <;> rfl
  rw [minus_apply,inner_neg_right,neg_neg] at hx
  rw [table_read]
  exact (congrArg (fun f : Fiber D 4 => ⟪f,(m:ℂ)⁻¹ • fullHop D.basis hs e F.ha f⟫) h).trans hx

include ha hp in
theorem spin_table_value (m e : ℝ) :
    restoredHS (jetTable D.basis hs F (spinBasis D 4) m 0 e) = (scalarDet D hs F m e : ℂ) := by
  obtain ⟨hn,he,hh⟩ := full_determinant D hs e m ha hp
  exact (det_table_eq (spinBasis D 4) _ _ hn _ rfl (fun i j => by
    rw [he,table_read,minus_apply,inner_neg_right,neg_neg]
    rfl) (zero_diagonal D hs F hp m e)).trans hh

variable (hm : 0 < m) {n : ℕ} (v w : Fin n → Fiber D 4)

def jointTable (m : ℝ) (e : ℝ) :=
  addProbes (spinBasis D 4) v (fun i => (m:ℂ)⁻¹ • w i)
    (jetTable D.basis hs F (spinBasis D 4) m 0 e)

include ha in
theorem joint_table_value (e : ℝ) :
    restoredHS (jointTable D hs F v w m e) = (scalarDet D hs F m e : ℂ) *
      UV.HeatLinkMarks.openMinor hs hm e F.ha hp v w := by
  have hT := full_skew hs e F.ha hp
  rw [jointTable,skew_probe _ _ _ _ (scaled_skew m hT) (scaled_right hm hT)
    (table_read D.basis hs F (spinBasis D 4) m e),spin_table_value D hs F ha hp]
  have hn := Complex.ofReal_ne_zero.mpr hm.ne'
  simp only [UV.HeatLinkMarks.openMinor,ContinuousLinearMap.smul_apply,map_smul,inv_smul_smul₀ hn]

theorem joint_table_smooth (m : ℝ) : ContDiff ℝ ∞ (jointTable D hs F v w m) := by
  have h := (table_smooth D.basis hs F (spinBasis D 4) m).1
  exact (h.fst.sub contDiff_const).prodMk
    ((((padKernel WholeIndex (Fin n)).restrictScalars ℝ).contDiff.comp h.snd).add contDiff_const)

include ha in
theorem open_jet_exhaustion (l : ℕ) (e : ℝ) :
    Tendsto (fun s : Finset WholeIndex =>
      iteratedDeriv l (restoredCut (borderSet (Fin n) s) ∘ jointTable D hs F v w m) e)
      atTop (𝓝 (iteratedDeriv l (fun t => (scalarDet D hs F m t : ℂ) *
        UV.HeatLinkMarks.openMinor hs hm t F.ha hp v w) e)) := by
  have he : restoredHS ∘ jointTable D hs F v w m = fun t =>
      (scalarDet D hs F m t : ℂ) * UV.HeatLinkMarks.openMinor hs hm t F.ha hp v w :=
    funext (joint_table_value D hs F ha hp hm v w)
  rw [← he]
  exact (((smooth_restored_weight (joint_table_smooth D hs F v w m)).2.2 l).tendsto_at
    (Set.mem_univ e)).comp (border_exhausts _)

end UV.CellSpectrum