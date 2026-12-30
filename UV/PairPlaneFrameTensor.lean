import UV.PairPlaneFrameAlgebra

/-! Reconstruct the pole tensor on the four-dimensional chart. The omitted zero mode never requires a preferred polarization. Longitudinal probes are annihilated on both sides. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Diagonal.Screen

set_option maxHeartbeats 1500000

open UV.SectorPlane
local notation "Q" => OSFourSpace

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

namespace Axes
variable {e : Direction} (U : Axes e)

def lift (A : Mat) (x y : Q) : ℂ :=
  ∑ i, ∑ j, (U.component x i : ℂ) * A i j * U.component y j

theorem lift_left (A : Mat) (y : Q) : U.lift A e.val y = 0 := by
  simp [lift,U.kill]

theorem lift_right (A : Mat) (x : Q) : U.lift A x e.val = 0 := by
  simp [lift,U.kill]

theorem lift_at (A : Mat) (i j : Fin 3) :
    U.lift A (U.pol i).val (U.pol j).val = A i j := by
  simp [lift, U.pair, apply_ite Complex.ofReal, mul_ite, ite_mul]

theorem lift_one (x y : Q) :
    U.lift 1 x y = ((⟪x,y⟫ - ⟪x,e.val⟫*⟪y,e.val⟫ : ℝ) : ℂ) := by
  rw [←U.resolve,Complex.ofReal_sum]
  simp [lift,Matrix.one_apply,mul_ite,ite_mul]

theorem lift_projector {r : ℝ} (hr : 0 < r) (x y : Direction) :
    U.lift 1 x.val y.val = (projectionT x y (r • e.val) : ℂ) := by
  rw [U.lift_one,projector_ray e U hr,U.resolve]

theorem lift_scale (c : ℂ) (A : Mat) (x y : Q) :
    c * U.lift A x y = U.lift (c • A) x y := by
  simp only [lift, Finset.mul_sum, Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Axes

def readMatrix {Z : Type} [TopologicalSpace Z] (A : Response Z)
    (r : ℝ) (z : Z) : Mat := Matrix.of fun i j => A i j (r,z)

theorem read_one {Z : Type} [TopologicalSpace Z] (r : ℝ) (z : Z) :
    readMatrix 1 r z = 1 := by
  ext i j
  simp only [readMatrix,Matrix.of_apply, Matrix.one_apply]
  split <;> rfl

def poleMatrix (J : ℕ → Transverse) (n : ℕ) (r : ℝ) : Mat :=
  Matrix.of fun i j => transversePole J n i j r

theorem pole_scale {Z : Type} [TopologicalSpace Z] (F : ℕ → Response Z)
    (n : ℕ) {r : ℝ} (hr : 0 < r) (z : Z) :
    (r:ℂ)^2 • poleMatrix (slice F z) n r = readMatrix (residue F n) r z := by
  ext i j
  simp only [poleMatrix,Matrix.smul_apply,smul_eq_mul,transversePole,
    residue_slice,readMatrix,Matrix.of_apply]
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))]

end UV.PairPlane.Diagonal.Screen
