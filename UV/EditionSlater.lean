import UV.OpticalEndpointBundleBinet
import UV.GrassmannBerezinIntegral

/-! The conditional vacuum on a finite test. Occupied and empty orbitals
are distinct summands. The exterior coefficient is computed before
averaging over any probability law. -/
noncomputable section
namespace UV.EditionSlater
open Matrix
open scoped ComplexConjugate

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
local notation "I" => Fin n
local notation "V" => Fin n ⊕ P

def projection (j : I → V) : (V → ℂ) →ₗ[ℂ] (I → ℂ) := LinearMap.funLeft ℂ ℂ j

/-- The full wedge of transferred occupied columns. -/
def slater (U : Matrix V V ℂ) :=
  ExteriorAlgebra.ιMulti ℂ n (fun i a => U a (Sum.inl i))

def amplitude (U : Matrix V V ℂ) (j : I → V) : ℂ :=
  berezinIntegral ℂ n (ExteriorAlgebra.map (projection j) (slater U))

def occupied (U : Matrix V V ℂ) := U.submatrix Sum.inl Sum.inl
def pair (U : Matrix V V ℂ) := U.submatrix Sum.inr Sum.inl

omit [Fintype P] [DecidableEq P] in
theorem minors (U : Matrix V V ℂ) (j : I → V) :
    amplitude U j = (U.submatrix j Sum.inl).det := by
  rw [amplitude,slater,ExteriorAlgebra.map_apply_ιMulti,berezin_integral_homogeneous,
    berezinHomogeneousForm_top,Module.Basis.det_apply]
  congr 1

theorem projections (U : Matrix V V ℂ) :
    amplitude U Sum.inl = (occupied U).det ∧
    ∀ i : I, ∀ p : P, (U *ᵥ Pi.single (Sum.inl i) 1) (Sum.inr p) = pair U p i := by
  classical
  constructor
  · exact minors _ _
  · intro i p
    simp [mulVec, dotProduct, Pi.single_apply, pair]

theorem vacuum_probability (U : Matrix V V ℂ) (hu : Uᴴ * U = 1) :
    ((‖amplitude U Sum.inl‖ ^ 2 : ℝ) : ℂ) = (1 - (pair U)ᴴ * pair U).det := by
  have h : (occupied U)ᴴ * occupied U + (pair U)ᴴ * pair U = 1 := by
    ext i j
    have a := congrArg (fun A => A (Sum.inl i) (Sum.inl j)) hu
    simpa [occupied, pair, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using a
  rw [←eq_sub_of_add_eq h, det_mul,det_conjTranspose,(projections U).1,
    Complex.sq_norm, ←Complex.mul_conj, mul_comm]
  rfl

theorem probability_sum (U : Matrix V V ℂ) (hu : Uᴴ * U = 1) :
    (∑ s : RoutingRowSet V I, ‖amplitude U (fun j => (routingRowEnum s j).1)‖^2) = 1 := by
  let A := U.submatrix id (Sum.inl : I → V)
  have hg : Aᴴ * A = 1 := by
    ext i j
    have a := congrArg (fun B => B (Sum.inl i) (Sum.inl j)) hu
    simpa [A,Matrix.mul_apply,Matrix.one_apply] using a
  have h := OpticalMoment.Magnetic.gram_rows A A
  rw [hg,Matrix.det_one] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, Complex.ofReal_sum, h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [minors,Complex.sq_norm,← Complex.mul_conj]
  rfl

end UV.EditionSlater
