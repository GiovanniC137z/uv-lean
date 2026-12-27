import UV.ZeroPlaneMarks
import UV.ChordFlatLattice

/-! Fourier matrix of the actual marked hopping operator. The position
periods determine a dual lattice. The normalization in the incoming and
outgoing modes uses physical cell volume. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders
open UV.RelativeSoft UV.RelativeSoft.Chord UV.BoundedHop UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace Matrix.Norms.L2Operator Classical
namespace UV.CellSpectrum

set_option maxHeartbeats 1500000

variable (D : ChordFrame)

def momentum : TorusMode ≃ (NormalReciprocalLattice D.reciprocal) := by
  let f : TorusMode → (NormalReciprocalLattice D.reciprocal) := fun k => ⟨D.mom k,(D.mem_reciprocal _).2 ⟨k,rfl⟩⟩
  exact Equiv.ofBijective f ⟨fun _ _ h => D.mom_inj (congrArg Subtype.val h), fun q => by
    obtain ⟨k,h⟩ := (D.mem_reciprocal _).mp q.property
    exact ⟨k,Subtype.ext h⟩⟩

theorem momentum_value (k : TorusMode) : (momentum D k : OSFourSpace) = D.mom k := rfl

theorem inverse_momentum (k : (NormalReciprocalLattice D.reciprocal)) : D.mom ((momentum D).symm k) = k :=
  congrArg Subtype.val ((momentum D).apply_symm_apply k)

theorem cell_basis_wave (k : TorusMode) :
    (cellBasis D k : OSFourSpace → ℂ) =ᵐ[cellVolume D.basis]
      normalizedWave D.basis (D.mom k) := by
  rw [basis_vector]
  exact cellMode_coe _ _

theorem sum_wave (s : Finset (NormalReciprocalLattice D.reciprocal)) (c : (NormalReciprocalLattice D.reciprocal) → ℂ) :
    ∀ᵐ x ∂cellVolume D.basis,
      (∑ q ∈ s, c q • cellBasis D ((momentum D).symm q) : Cell D) x =
      ∑ q ∈ s, c q * normalizedWave D.basis q x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 (cellVolume D.basis)
  | @insert q s h ih =>
    simp only [Finset.sum_insert h]
    filter_upwards [ih,Lp.coeFn_add (c q • cellBasis D ((momentum D).symm q))
      (∑ r ∈ s, c r • cellBasis D ((momentum D).symm r)),
      Lp.coeFn_smul (c q) (cellBasis D ((momentum D).symm q)),
      cell_basis_wave D ((momentum D).symm q)] with x hx he hs hc
    rw [he,Pi.add_apply,hs,Pi.smul_apply,hc,inverse_momentum,hx,smul_eq_mul]

variable {I : Type} [Fintype I] {σ : ℝ} (hs : 0 < σ) (F : UV.BoundedHop.Field)
  (u : I → UnitVector OSFourSpace) (p : I → (NormalReciprocalLattice D.reciprocal)) (a : I → ℂ) (h : PlaneField F u p a)

def outputs (k : TorusMode) (n : ℕ) : Finset (NormalReciprocalLattice D.reciprocal) :=
  Finset.univ.image (frequency p (momentum D k) : (Fin n → I) → (NormalReciprocalLattice D.reciprocal))

include h in
theorem marked_expansion (n : ℕ) (k : TorusMode) (i j : Fin 4) :
    markedCell D hs F n 0 i j k =
      ∑ q ∈ outputs D p k n,
        hop σ u p a n q (momentum D k) i j • cellBasis D ((momentum D).symm q) := by
  apply Lp.ext
  filter_upwards [marked_cell_read D hs F n 0 i j k,
    sum_wave D (outputs D p k n) (fun q => hop σ u p a n q (momentum D k) i j)] with x hx hy
  rw [hx,hy,normalizedWave,mul_assoc,← momentum_value]
  rw [plane_mark_read F u p a h hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  unfold normalizedWave
  ring

theorem coefficient_absent (n : ℕ) (l k : TorusMode) (hl : momentum D l ∉ outputs D p k n) :
    hop σ u p a n (momentum D l) (momentum D k) = 0 := by
  apply Finset.sum_eq_zero
  intro f hf
  exact if_neg fun he => hl (Finset.mem_image.mpr ⟨f,hf,he⟩)

include h in
theorem marked_matrix (n : ℕ) (l k : TorusMode) (i j : Fin 4) :
    ⟪spinBasis D 4 (i,l),jetOp D.basis hs F n 0 (spinBasis D 4 (j,k))⟫ =
      hop σ u p a n (momentum D l) (momentum D k) i j := by
  rw [marked_pair,marked_expansion D hs F u p a h,inner_sum]
  have he (q : (NormalReciprocalLattice D.reciprocal)) : ⟪cellBasis D l,cellBasis D ((momentum D).symm q)⟫ =
      if momentum D l = q then 1 else 0 := by
    rw [orthonormal_iff_ite.mp (cellBasis D).orthonormal]
    simp [Equiv.eq_symm_apply]
  simp only [inner_smul_right,he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
  split
  · rfl
  · rename_i hi
    rw [coefficient_absent D u p a n l k hi]
    rfl

include hs in
theorem unmarked_matrix (l k : TorusMode) :
    hop σ u p a 0 (momentum D l) (momentum D k) =
      if k=l then kinetic σ (D.mom k) else 0 := by
  simp only [hop,Fintype.sum_unique,frequency,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero,Equiv.apply_eq_iff_eq,Finset.prod_empty,one_smul]
  split
  · simpa [chord,plusTransform,momentum_value] using spin_transform hs (D.mom k)
  · rfl

end UV.CellSpectrum