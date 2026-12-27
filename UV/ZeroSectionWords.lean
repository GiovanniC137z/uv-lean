import UV.ZeroHeatBorder
import UV.ZeroBorderTaylor

/-! Every finite compression produces precisely the closed permutations
and the open charged paths of the bordered electric expansion. The
unmarked factor stays outside the sum and is removed only once. -/

noncomputable section
open UV.SectorPlane UV.HeatLinkMarks UV.WilsonCharge UV.BoundedHop UV.RelativeSoft
open UV.FurtherCurvatureShell UV.HeatLinkMarks.ElectricOrders Matrix Filter
open scoped ComplexInnerProductSpace ComplexConjugate ContDiff Topology
namespace UV.CellSpectrum

open private det_reindex from UV.WilsonChargeProbeCut

variable (D : ChordFrame) {σ m : ℝ} (hs : 0 < σ) (F : UV.BoundedHop.Field)
  (hp : LatticePeriodic D.basis F.A) {n : ℕ} (v w : Fin n → Fiber D 4)
  (s : Finset WholeIndex)

def sectionMatrix (m : ℝ) (t : ℝ) :=
  1+hsSection s (jetTable D.basis hs F (spinBasis D 4) m 0 t).2

def sectionWords (m : ℝ) (l : ℕ) :=
  finiteWords (sectionMatrix D hs F s m) (leftTest (spinBasis D 4) s v)
    (rightTest (spinBasis D 4) s (fun i => (m:ℂ)⁻¹ • w i)) l

set_option maxHeartbeats 3000000

include hp in
theorem section_unit (m t : ℝ) : IsUnit (sectionMatrix D hs F s m t) := by
  have h := (skew_sections (spinBasis D 4) s (scaled_skew m (full_skew hs t F.ha hp))).1
  rw [section_shift] at h
  have ht : hsSection s (jetTable D.basis hs F (spinBasis D 4) m 0 t).2 =
      schurSection (spinBasis D 4) s ((m:ℂ)⁻¹ • fullHop D.basis hs t F.ha) :=
    Matrix.ext fun i j => table_read D.basis hs F (spinBasis D 4) m t i.val j.val
  rw [sectionMatrix,ht]
  exact h

theorem section_entry_smooth (m : ℝ) (i j : s) :
    ContDiff ℝ ∞ (fun t => sectionMatrix D hs F s m t i j) := by
  have ht := (table_smooth D.basis hs F (spinBasis D 4) m).1
  exact contDiff_const.add (((entryFunctional i.val j.val).restrictScalars ℝ).contDiff.comp ht.snd)

include hp in
theorem cut_determinant (m t : ℝ) :
    restoredCut (borderSet (Fin n) s) (jointTable D hs F v w m t) =
      (fromBlocks (sectionMatrix D hs F s m t)
        (rightTest (spinBasis D 4) s (fun i => (m:ℂ)⁻¹ • w i))
        (-leftTest (spinBasis D 4) s v) 0).det := by
  let A := hsSection s (jetTable D.basis hs F (spinBasis D 4) m 0 t).2
  let U := leftTest (spinBasis D 4) s v
  let V := rightTest (spinBasis D 4) s (fun i => (m:ℂ)⁻¹ • w i)
  have hd : A.trace = 0 := by
    simp [A,trace,Matrix.diag,hsSection,fourierSection,zero_diagonal D hs F hp m t]
  have h1 : 1+fromBlocks A V (-U) (-1) = fromBlocks (1+A) V (-U) 0 := by
    rw [←fromBlocks_one,fromBlocks_add]
    simp
  have tr : (fromBlocks A V (-U) (-1)).trace = A.trace-(Fintype.card (Fin n):ℂ) := by
    simp only [trace,Matrix.diag,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₂,
      Matrix.neg_apply,Matrix.one_apply_eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_neg,mul_one,sub_eq_add_neg]
  rw [restoredCut,jointTable,det_reindex _ (borderEquiv (Fin n) s),probe_matrix]
  change Complex.exp (0-(Fintype.card (Fin n):ℂ))*regularizedDet (fromBlocks A V (-U) (-1)) =
    (fromBlocks (1+A) V (-U) 0).det
  rw [regularizedDet,h1,tr,hd,mul_left_comm,←Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]

include hp in
theorem electric_words (m : ℝ) (l : ℕ) :
    response (restoredCut (borderSet (Fin n) s) ∘ jointTable D hs F v w m) l =
      (sectionMatrix D hs F s m 0).det * sectionWords D hs F v w s m l := by
  simp only [Function.comp_def,cut_determinant D hs F hp]
  exact bordered_order _ _ _ (section_entry_smooth D hs F s m)
    (section_unit D hs F hp s m 0) l

theorem word_exhaustion (ha : ContDiff ℝ ∞ F.A) (hm : 0 < m) (l : ℕ) :
    Tendsto (fun q : Finset WholeIndex =>
      (sectionMatrix D hs F q m 0).det * sectionWords D hs F v w q m l) atTop
      (𝓝 (response (fun t => (scalarDet D hs F m t : ℂ) *
        UV.HeatLinkMarks.openMinor hs hm t F.ha hp v w) l)) := by
  simp_rw [← electric_words D hs F hp]
  exact (open_jet_exhaustion D hs F ha hp hm v w l 0).div_const _

end UV.CellSpectrum