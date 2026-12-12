import UV.SectorPlaneGaugeMultiplier
import UV.BRST

/-! Fixed-sector photon coefficient and normalized gauge variation.
The running unit has a nonzero-carrier domain. The fixed vectorial pole
keeps its own height and orientation throughout the calculation. -/
noncomputable section
namespace UV.SectorPlane
open UV.Carrier
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E]

def Plane.canonicalPhoton (d : Plane E) (ε : Evolution) (h : Height) (φ : ℂ → ℂ)
    (a : ℝ) (u v : ConeUnitDirection) (q : MassiveMomentum) :=
  directed (d.scalarKernelReadout ε a φ h (shellSquare q.1 q.2)) *
    directed (d.maxwellCoefficient ε h 1 u v q)

def Plane.rawPhoton (d : Plane E) (ε : Evolution) (h : Height) (φ : ℂ → ℂ)
    (a : ℝ) (u v : ConeUnitDirection) (q : MassiveMomentum) (_ : q.1 ≠ 0) :=
  directed (d.scalarKernelReadout ε a φ h (shellSquare q.1 q.2)) *
    directed ((axialSign q.1:ℂ)*d.maxwellCoefficient ε h 1 u v q)

theorem Plane.tagged_canonical (d : Plane E) (ε : Evolution) (h : Height) (φ : ℂ → ℂ)
    (a : ℝ) (u v : ConeUnitDirection) (q : MassiveMomentum) (hq : q.1 ≠ 0) :
    let w := shellSquare q.1 q.2
    let G := (coneCovector (WithLp.ofLp u.val) (WithLp.ofLp v.val) : ℂ)
    let tag := directed (axialSign q.1 : ℂ)
    d.rawPhoton ε h φ a u v q hq = tag * d.canonicalPhoton ε h φ a u v q ∧
    tag * d.rawPhoton ε h φ a u v q hq = d.canonicalPhoton ε h φ a u v q ∧
    d.canonicalPhoton ε h φ a u v q =
      -directed (Complex.I * (d.eta ε : ℂ)) *
      directed (φ (-(a : ℂ)^2 * d.shiftedShellCoefficient ε h w)) *
      (directed G * d.poleInverse ε h w) := by
  intro w G tag
  have r : d.rawPhoton ε h φ a u v q hq = tag * d.canonicalPhoton ε h φ a u v q := by
    rw [rawPhoton,directed_mul,canonicalPhoton,mul_left_comm]
  refine ⟨r,?_,?_⟩
  · have t : tag*tag=1 := by
      unfold tag
      rw [←directed_mul,←Complex.ofReal_mul,←sq,←sq_abs,axialSign_abs hq,one_pow,Complex.ofReal_one,directed_one]
    rw [r,←mul_assoc,t,one_mul]
  · have p : directed (d.poleCoefficient ε h w) = d.poleInverse ε h w := by
      simp [d.pole_coefficient_eq_inv,d.pole_inverse_complex,Plane.shiftedShellCoefficient]
    rw [←p]
    unfold canonicalPhoton maxwellCoefficient
    apply quotientCharacterEquiv.injective
    ext <;> simp [directed,Plane.scalarKernelReadout,w,G] <;> ring

end UV.SectorPlane

namespace UV
/-- On the common admissible domain the unnormalized functional differentiates
by insertion. The Ward identity for the two tests cancels both terms of the quotient. -/
theorem normalized_gauge_expectation {A : Type*} [Ring A] [Algebra ℚ A]
    {σ : GradingInvolution A} (s : ClosedBRST σ) (F : ℝ → A →ₗ[ℚ] ℂ) (ζ : ℝ) (O Ψ : A)
    (closed : s.derivative.d O = 0) (hom : σ.parity O = O ∨ σ.parity O = -O)
    (unit : F ζ 1 ≠ 0)
    (domain : Set A) (h1 : 1 ∈ domain) (ho : O ∈ domain) (hp : Ψ ∈ domain) (hop : O*Ψ ∈ domain)
    (variation : ∀ U ∈ domain, HasDerivAt (fun t => F t U) (-F ζ (U*s.derivative.d Ψ)) ζ)
    (ward : ∀ U ∈ domain, F ζ (s.derivative.d U)=0) :
    let N := fun t U => F t U / F t 1
    HasDerivAt (fun t => N t O)
      (-N ζ (O*s.derivative.d Ψ) + N ζ O * N ζ (s.derivative.d Ψ)) ζ ∧
    deriv (fun t => N t O) ζ = 0 := by
  intro N
  have hd : HasDerivAt (fun t => N t O)
      (-N ζ (O*s.derivative.d Ψ) + N ζ O * N ζ (s.derivative.d Ψ)) ζ := by
    convert (variation O ho).div (variation 1 h1) unit using 1
    unfold N
    rw [one_mul]
    field_simp
    ring
  have h := ward _ hop
  rw [s.derivative.leibniz,closed,zero_mul,zero_add,if_pos rfl] at h
  have huv : F ζ (O*s.derivative.d Ψ) = 0 := by
    rcases hom with hx|hx <;> simpa [hx] using h
  exact ⟨hd, by rw [hd.deriv]; simp [N,huv,ward _ hp]⟩

end UV
