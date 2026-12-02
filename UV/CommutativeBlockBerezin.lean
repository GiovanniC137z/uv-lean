import UV.GrassmannBerezinIntegral

/-! The signed ordinary-block Berezin law over any commutative coefficient
ring, including rings with nilpotents. Invertible blocks are represented
as units, so the inverse Berezinian is the actual unit inverse. This is
an algebraic oriented-volume statement; the positive real even measure
is separately treated in `MixedBerezinChangeOfVariables`. -/

noncomputable section

namespace UV

variable (R : Type*) [CommRing R]

def ordinaryBlockBerezinianUnit (m n : ℕ)
    (E : (Matrix (Fin m) (Fin m) R)ˣ)
    (O : (Matrix (Fin n) (Fin n) R)ˣ) : Rˣ :=
  Units.map (Matrix.detMonoidHom : Matrix (Fin m) (Fin m) R →* R) E *
    (Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) R →* R) O)⁻¹

theorem commutative_block_berezin_volume (m n : ℕ)
    (E : (Matrix (Fin m) (Fin m) R)ˣ)
    (O : (Matrix (Fin n) (Fin n) R)ˣ)
    (v : Fin m → (Fin m → R)) (P : ExteriorAlgebra R (Fin n → R)) :
    (Pi.basisFun R (Fin m)).det (Matrix.toLin' (↑(E⁻¹) : Matrix _ _ R) ∘ v) *
      berezinIntegral R n (oddCoordinateSubstitution R n (↑O) P) =
      (↑((ordinaryBlockBerezinianUnit R m n E O)⁻¹) : R) *
        ((Pi.basisFun R (Fin m)).det v * berezinIntegral R n P) := by
  rw [Module.Basis.det_comp, LinearMap.det_toLin',
    berezin_integral_coordinate_substitution]
  simp only [ordinaryBlockBerezinianUnit, mul_inv_rev, inv_inv, Units.val_mul]
  change ((↑((Units.map Matrix.detMonoidHom E)⁻¹) : R) *
      (Pi.basisFun R (Fin m)).det v) *
      ((↑(Units.map Matrix.detMonoidHom O) : R) * berezinIntegral R n P) = _
  ring

end UV
