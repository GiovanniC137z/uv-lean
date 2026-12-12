import UV.LockedChannel
import UV.SectorPlaneGaugeMultiplier

/-! Massive gauge and spinor coefficients at positive regulator height.
The pole unit is fixed when the sign of the real axial component changes. -/
noncomputable section
open UV.Carrier
open scoped UV.SectorPlane
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E]
variable (diamond : Plane E) (ε : Evolution) (h : Height)

theorem Plane.pole_difference (w ζ : ℝ) {m : ℝ} (hm : m ≠ 0) :
    let R := fun b => diamond.poleCoefficient ε h (w-b)
    (1-(ζ:ℂ))*R (m^2)*R (ζ*m^2) = (R (m^2) - R (ζ*m^2))/(m:ℂ)^2 := by
  have h₁ : diamond.shiftedShellCoefficient ε h (w-m^2) ≠ 0 :=
    diamond.shifted_denominator_ne_zero ε h _
  have h₂ : diamond.shiftedShellCoefficient ε h (w-ζ*m^2) ≠ 0 :=
    diamond.shifted_denominator_ne_zero ε h _
  simp only [diamond.pole_coefficient_eq_inv]
  have haux (X Y : ℂ) (hx : X ≠ 0) (hy : Y ≠ 0)
      (hd : Y-X = (1-(ζ:ℂ))*(m:ℂ)^2) :
      (1-(ζ:ℂ))*X⁻¹*Y⁻¹ = (X⁻¹-Y⁻¹)/(m:ℂ)^2 := by
    have hmc := Complex.ofReal_ne_zero.mpr hm
    field_simp
    linear_combination -hd
  apply haux _ _ h₁ h₂
  unfold Plane.shiftedShellCoefficient
  push_cast
  ring

/-- Pair both slots against real unit directions. This splitting remains
valid at ζ = 1 and does not divide by the separation of the poles. -/
theorem Plane.massive_tensor (φ : ℂ → ℂ) (a ζ : ℝ) {m : ℝ} (hm : m ≠ 0)
    (u v : ConeUnitDirection) (q : MassiveMomentum) :
    let w := shellSquare q.1 q.2
    let F := diamond.scalarKernelReadout ε a φ h w
    let G := (coneCovector (WithLp.ofLp u.val) (WithLp.ofLp v.val) : ℂ)
    let B := (coneCovector (WithLp.ofLp u.val) q : ℂ) * (coneCovector (WithLp.ofLp v.val) q : ℂ)
    let R := fun b => diamond.poleCoefficient ε h (w-b)
    let D := fun b => diamond.poleInverse ε h (w-b)
    directed F * D (m^2) * (directed G - directed ((1-(ζ:ℂ))*B) * D (ζ*m^2)) =
      directed (F*(G*R (m^2) - B*((R (m^2)-R (ζ*m^2))/(m:ℂ)^2))) := by
  intro w F G B R D
  have hr (b : ℝ) : D b = directed (R b) := by
    simp [D,R,diamond.pole_coefficient_eq_inv,diamond.pole_inverse_complex,Plane.shiftedShellCoefficient]
  have hs : (1-(ζ:ℂ))*R (m^2)*R (ζ*m^2) = (R (m^2)-R (ζ*m^2))/(m:ℂ)^2 :=
    diamond.pole_difference ε h w ζ hm
  have hsub (z t : ℂ) : directed z - directed t = directed (z-t) := by
    apply quotientCharacterEquiv.injective
    rw [map_sub,directed_characters,directed_characters,directed_characters,map_sub]
  rw [hr,hr,←directed_mul,←directed_mul,hsub,←directed_mul,←hs]
  congr 1
  ring

def lorentzComponents (q : MassiveMomentum) : Fin 4 → ℝ :=
  ![q.1,q.2 0,q.2 1,q.2 2]

theorem lorentz_shell (q : MassiveMomentum) :
    feynmanLorentzSquare (lorentzComponents q) = shellSquare q.1 q.2 := by
  simp [feynmanLorentzSquare,lorentzComponents,shellSquare,EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ]
  ring

theorem Plane.spinor_entry [NormedSpace ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : Fin 4 → Matrix ι ι ℂ) (φ : ℂ → ℂ) (a m : ℝ) (q : MassiveMomentum)
    (hq : q.1 ≠ 0) (i j : ι) :
    let S := diagonalCliffordSlash γ (fun l => (lorentzComponents q l : ℂ))
    let N := Complex.I * ((diamond.eta ε * axialSign q.1 : ℝ) : ℂ)
    let w := shellSquare q.1 q.2
    let R := diamond.scalarKernelReadout ε a φ h w * diamond.poleCoefficient ε h (w-m^2)
    let A := directed ((S + (m:ℂ) • (1:Matrix ι ι ℂ)) i j) *
      diamond.scalarLine ε h φ a m q.1 q.2 hq
    ‖(diamond.runningUnit q.1 hq:E)‖ = 1 ∧
    A = directed N * directed ((R • (S + (m:ℂ) • (1:Matrix ι ι ℂ))) i j) ∧
    (quotientCharacterEquiv A).2 = star (quotientCharacterEquiv A).1 := by
  intro S N w R A
  have he : A = directed N * directed ((R • (S + (m:ℂ) • (1:Matrix ι ι ℂ))) i j) := by
    unfold A Plane.scalarLine R Plane.scalarKernelReadout N w
    rw [diamond.pole_coefficient_eq_inv,diamond.pole_inverse_complex]
    simp only [Plane.shiftedShellCoefficient,Matrix.smul_apply,smul_eq_mul,←directed_mul]
    congr 1
    ring
  refine ⟨(diamond.runningUnit q.1 hq).property,he,?_⟩
  rw [he,←directed_mul,directed_characters]
  rfl

theorem Plane.finite_spinor_check {A : Type*} [Ring A] [Algebra ℂ A] (γ : Fin 4 → A)
    (hγ : ∀ i j, γ i * γ j + γ j * γ i =
      if i = j then (2 * lorentzMetricDiagonal i) • (1 : A) else 0)
    (q : MassiveMomentum) (m : ℝ) :
    let S := diagonalCliffordSlash γ (fun l => (lorentzComponents q l : ℂ))
    let D := shellSquare q.1 q.2 - m^2
    let R := diamond.poleCoefficient ε h D
    (S - (m:ℂ) • (1:A)) * (R • (S + (m:ℂ) • (1:A))) =
      ((D:ℂ) * R) • (1:A) ∧ (D:ℂ)*R ≠ 1 := by
  have he := dirac_finite_boundary_check γ hγ (lorentzComponents q) m (diamond.eta ε) h
  have hd := diamond.displacement_ne ε h
  simp only [lorentz_shell,div_eq_mul_inv] at he
  simp only [diamond.pole_coefficient_eq_inv,Plane.shiftedShellCoefficient]
  refine ⟨he,?_⟩
  rw [←div_eq_mul_inv]
  exact dirac_regulated_scalar_factor_ne_one _ (left_ne_zero_of_mul hd) h.property.ne'

end UV.SectorPlane
