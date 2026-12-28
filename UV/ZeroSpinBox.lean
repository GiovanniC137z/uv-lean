import UV.ZeroSpinContacts

/-! Equality of the finite response of a genuine compression and
the spin-labelled charged packet. Probe columns have their physical
scale and the vacuum scalar is retained exactly once. -/

noncomputable section
open Matrix Polynomial UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders UV.SectorPlane
open UV.WilsonCharge UV.RelativeSoft UV.FurtherCurvatureShell UV.BoundedHop
open scoped ComplexInnerProductSpace
namespace UV.CellSpectrum

set_option maxHeartbeats 1800000

variable (D : ChordFrame) (q : Finset TorusMode) {σ m : ℝ} (hs : 0 < σ)
  (F : UV.BoundedHop.Field) (hp : LatticePeriodic D.basis F.A)
  {n : ℕ} (v w : Fin n → Fiber D 4)

def spinBorderRows : Matrix (Fin n) (Carrier q) ℂ :=
  fun i j => ⟪v i,spinBasis D 4 (j.1,j.2.val)⟫

def columns : Matrix (Carrier q) (Fin n) ℂ :=
  fun j i => ⟪spinBasis D 4 (j.1,j.2.val),w i⟫

include hp in
theorem spin_reindex (m t : ℝ) :
    restoredCut (borderSet (Fin n) (spinBox q)) (jointTable D hs F v w m t) =
      (fromBlocks (spinMatrix D q hs F m t)
        ((m:ℂ)⁻¹ • columns D q w) (-spinBorderRows D q v) 0).det := by
  let A := sectionMatrix D hs F (spinBox q) m t
  let B := rightTest (spinBasis D 4) (spinBox q) (fun i => (m:ℂ)⁻¹ • w i)
  let C₁ := leftTest (spinBasis D 4) (spinBox q) v
  let ρ : Carrier q ⊕ Fin n ≃ ↥(spinBox q) ⊕ Fin n :=
    Equiv.sumCongr (spinBoxEquiv q) (Equiv.refl (Fin n))
  have he : (fromBlocks A B (-C₁) 0).submatrix ρ ρ =
      fromBlocks (spinMatrix D q hs F m t) ((m:ℂ)⁻¹ • columns D q w) (-spinBorderRows D q v) 0 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · exact inner_smul_right (spinBasis D 4 (i.1,i.2.val)) (w j) (m:ℂ)⁻¹
    · rfl
    · rfl
  rw [cut_determinant D hs F hp,←he,det_submatrix_equiv_self]

def freeScalar (m σ : ℝ) := ((m:ℂ)⁻¹ • freeBlock m σ (carriers D q)).det

include hp in
theorem spin_packet (hm : 0 < m) {I : Type} [Fintype I] (u : I → UnitVector OSFourSpace)
    (p : I → NormalReciprocalLattice D.reciprocal) (a : I → ℂ)
    (h : PlaneField F u p a) (l : ℕ) :
    response (restoredCut (borderSet (Fin n) (spinBox q)) ∘ jointTable D hs F v w m) l =
      freeScalar D q m σ *
        packet m σ (carriers D q) u p a (spinBorderRows D q v) (columns D q w) l := by
  simp only [Function.comp_def,spin_reindex D q hs F hp]
  exact packet_response hm σ _ u p a _ _ l _ (spin_matches D q hs F u p a h hm l)

end UV.CellSpectrum