import UV.ZeroPlaneMatrix
import UV.ZeroWindowEntry
import UV.ZeroMassBorder

/-! Identify the ordinary, unscaled heat-link Fourier symbol at
zero marks and every positive contact at its exact electric degree.
The carrier includes all four spins at each retained frequency. -/

noncomputable section
open Matrix Polynomial UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders UV.SectorPlane
open UV.WilsonCharge UV.RelativeSoft UV.FurtherCurvatureShell UV.BoundedHop
open scoped ComplexInnerProductSpace
namespace UV.CellSpectrum

set_option maxHeartbeats 1500000

variable (D : ChordFrame) (q : Finset TorusMode) {σ m : ℝ} (hs : 0 < σ)
  (F : UV.BoundedHop.Field) {I : Type} [Fintype I] (u : I → UnitVector OSFourSpace)
  (p : I → NormalReciprocalLattice D.reciprocal) (a : I → ℂ) (h : PlaneField F u p a)

def carriers (i : q) := momentum D i.val

def spinMatrix (m t : ℝ) :=
  (sectionMatrix D hs F (spinBox q) m t).submatrix (spinBoxEquiv q) (spinBoxEquiv q)

include h

theorem spin_derivative (m : ℝ) (i j : Carrier q) (l : ℕ) :
    iteratedDeriv l (fun t => spinMatrix D q hs F m t i j) 0 =
      (if l = 0 then (1 : Matrix (Carrier q) (Carrier q) ℂ) i j else 0) +
        (m:ℂ)⁻¹ * hop σ u p a l (carriers D q i.2) (carriers D q j.2) i.1 j.1 := by
  have he := section_entry_jet D hs F (spinBox q) m (spinBoxEquiv q i) (spinBoxEquiv q j) l
  have ho : (1 : Matrix (spinBox q) (spinBox q) ℂ) (spinBoxEquiv q i) (spinBoxEquiv q j) =
      (1 : Matrix (Carrier q) (Carrier q) ℂ) i j := by
    simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq]
  rw [ho] at he
  refine he.trans ?_
  unfold carriers
  rw [← marked_matrix D hs F u p a h l i.2.val j.2.val i.1 j.1]
  rfl

theorem spin_initial (hm : 0 < m) (i j : Carrier q) :
    spinMatrix D q hs F m 0 i j = (m:ℂ)⁻¹ * freeBlock m σ (carriers D q) i j := by
  have he := spin_derivative D q hs F u p a h m i j 0
  rw [iteratedDeriv_zero,if_pos rfl] at he
  rw [he,carriers,carriers,unmarked_matrix D hs u p a]
  rcases i with ⟨i,l⟩
  rcases j with ⟨j,k⟩
  by_cases hkl : k=l
  · subst l
    have hn : (m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    simp [freeBlock,blockDiagonal_apply,freeSymbol,carriers,momentum_value,
      Matrix.one_apply,Matrix.smul_apply,mul_add,hn]
  · have hv : k.val ≠ l.val := fun e => hkl (Subtype.ext e)
    simp [hv,Ne.symm hkl,freeBlock,blockDiagonal_apply,Matrix.one_apply]

theorem spin_matches (hm : 0 < m) (n : ℕ) (i j : Carrier q) :
    Matches n (fun t => spinMatrix D q hs F m t i j)
      (C (m:ℂ)⁻¹ * (C (freeBlock m σ (carriers D q) i j) +
        X * interaction (carriers D q) σ u p a n i j)) := by
  rw [mul_add,←map_mul,←spin_initial D q hs F u p a h hm,mul_left_comm (C _) X]
  apply matches_origin
  · exact section_entry_smooth D hs F (spinBox q) m (spinBoxEquiv q i) (spinBoxEquiv q j)
  · intro l hl
    rw [coeff_C_mul,interaction_coeff _ _ _ _ _ _ _ hl,response,
      spin_derivative D q hs F u p a h,if_neg (Nat.succ_ne_zero _),zero_add,div_eq_mul_inv]
    ring

end UV.CellSpectrum