import UV.ExpandedFredholmAnalyticDeterminant
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Adjoint and bounded-factor identities for the actual ordinary nuclear
Fredholm determinant. These algebraic identities concern the existing
principal-minor definition. They do not assume determinant reality or
nonvanishing, and do not by themselves identify a physical Dirac family.
-/

noncomputable section
open Complex Matrix
open scoped InnerProductSpace ComplexConjugate

namespace UV.ExpandedFredholm

variable {I H K : Type*} [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Taking the adjoint of a rank-one representation conjugates every
principal minor. -/
theorem nuclear_minor_conj (v u : I → H) (t : Finset I) :
    conj (nuclearMinor v u t) = nuclearMinor u v t := by
  unfold nuclearMinor
  change star (Matrix.det (fun i j : t => -inner ℂ (v i) (u j))) =
    Matrix.det (fun i j : t => -inner ℂ (u i) (v j))
  rw [← Matrix.det_conjTranspose]
  congr 1
  ext i j
  simp only [Matrix.conjTranspose_apply, star_neg, RCLike.star_def,
    inner_conj_symm]

/-- The ordinary determinant of the adjoint is the complex conjugate of
the original determinant, for the explicit rank-one representations. -/
theorem nuclear_det_conj (v u : I → H) :
    conj (SectorPlane.schurNuclearDet v u) = SectorPlane.schurNuclearDet u v := by
  unfold SectorPlane.schurNuclearDet
  rw [Complex.conj_tsum]
  exact tsum_congr (fun t => nuclear_minor_conj v u t)

theorem nuclear_minor_isometry (U : H →ₗᵢ[ℂ] K) (v u : I → H) (t : Finset I) :
    nuclearMinor (fun i => U (v i)) (fun i => U (u i)) t = nuclearMinor v u t := by
  unfold nuclearMinor
  congr 1
  ext i j
  rw [U.inner_map_map]

/-- Unitary conjugation is a special case of this isometric invariance. -/
theorem nuclear_det_isometry (U : H →ₗᵢ[ℂ] K) (v u : I → H) :
    SectorPlane.schurNuclearDet (fun i => U (v i)) (fun i => U (u i)) =
      SectorPlane.schurNuclearDet v u := by
  unfold SectorPlane.schurNuclearDet
  exact tsum_congr (fun t => nuclear_minor_isometry U v u t)

theorem nuclear_minor_smul_left (v u : I → H) (z : ℂ) (t : Finset I) :
    nuclearMinor (fun i => z • v i) u t =
      nuclearMinor v (fun i => conj z • u i) t := by
  unfold nuclearMinor
  congr 1
  ext i j
  simp only [inner_smul_left, inner_smul_right]

theorem nuclear_det_smul_left (v u : I → H) (z : ℂ) :
    SectorPlane.schurNuclearDet (fun i => z • v i) u =
      SectorPlane.schurNuclearDet v (fun i => conj z • u i) := by
  unfold SectorPlane.schurNuclearDet
  exact tsum_congr (fun t => nuclear_minor_smul_left v u z t)

theorem nuclear_det_conj_coupling (v u : I → H) (z : ℂ) :
    conj (SectorPlane.schurNuclearDet v (fun i => z • u i)) =
      SectorPlane.schurNuclearDet u (fun i => conj z • v i) := by
  rw [nuclear_det_conj, nuclear_det_smul_left]

variable [CompleteSpace H] [CompleteSpace K]

/-- Bounded-factor exchange for the principal minors. In operator terms,
this moves a bounded factor across a nuclear rank-one representation. -/
theorem nuclear_minor_bounded_exchange (B : H →L[ℂ] K)
    (v : I → K) (u : I → H) (t : Finset I) :
    nuclearMinor v (fun i => B (u i)) t =
      nuclearMinor (fun i => B.adjoint (v i)) u t := by
  unfold nuclearMinor
  congr 1
  ext i j
  rw [ContinuousLinearMap.adjoint_inner_left]

/-- Cyclicity with one bounded factor and one explicitly nuclear factor.
No Hilbert--Schmidt assumption is imposed on the bounded factor. -/
theorem nuclear_det_bounded_exchange (B : H →L[ℂ] K)
    (v : I → K) (u : I → H) :
    SectorPlane.schurNuclearDet v (fun i => B (u i)) =
      SectorPlane.schurNuclearDet (fun i => B.adjoint (v i)) u := by
  unfold SectorPlane.schurNuclearDet
  exact tsum_congr (fun t => nuclear_minor_bounded_exchange B v u t)

omit [DecidableEq I] in
/-- The exchanged representation remains nuclear whenever the initial
rank-one norm products are summable. -/
theorem nuclear_bounded_exchange_summable (B : H →L[ℂ] K)
    (v : I → K) (u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) :
    Summable (fun i => ‖B.adjoint (v i)‖ * ‖u i‖) := by
  apply (hs.mul_left ‖B.adjoint‖).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (B.adjoint.le_opNorm (v i)) (norm_nonneg (u i))

end UV.ExpandedFredholm
