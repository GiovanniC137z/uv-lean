import UV.TrialGaugeFermion
import UV.CliffordContact

/-! Field variations of the covariant Euclidean Laplacian on one copy.
Commutativity of the two multiplication variations is used only in
the reduction to the Abelian contact. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace UV.SectorPlane.Trial
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

def lap (D : Slots A) := -(∑ i, D i * D i)
def mixed (P Q : Slots A) := -(∑ i, (P i * Q i + Q i * P i))
def vary (D P : Slots A) (s : ℂ) : Slots A := fun i => D i + s • P i
def insertion (e : ℝ) (P : Slots A) : Slots A := fun i => (Complex.I * (e:ℂ)) • P i
def slash (γ D : Slots A) := ∑ i, γ i * D i
def bare (γ : Slots A) (m : ℝ) (D : Slots A) := slash γ D + (m:ℂ) • (1:A)
def half (X Y : A) := (2:ℂ)⁻¹ • (X*Y+Y*X)

variable (D P Q γ : Slots A)

@[simp] theorem vary_zero : vary D P 0 = D := by ext i; simp [vary]

theorem vary_deriv (s : ℂ) (i : Fin 4) :
    HasDerivAt (fun t => vary D P t i) (P i) s := by
  simpa [vary] using ((hasDerivAt_id' s).smul_const (P i)).const_add (D i)

theorem lap_deriv (s : ℂ) :
    HasDerivAt (fun t => lap (vary D P t)) (mixed P (vary D P s)) s := by
  unfold lap mixed
  apply HasDerivAt.neg
  apply HasDerivAt.fun_sum
  intro i _
  exact (vary_deriv D P s i).mul (vary_deriv D P s i)

theorem mixed_deriv (s : ℂ) :
    HasDerivAt (fun t => mixed P (vary D Q t)) (mixed P Q) s := by
  unfold mixed
  apply HasDerivAt.neg
  apply HasDerivAt.fun_sum
  intro i _
  exact ((vary_deriv D Q s i).const_mul (P i)).add ((vary_deriv D Q s i).mul_const (P i))

theorem bare_deriv (m : ℝ) (s : ℂ) :
    HasDerivAt (fun t => bare γ m (vary D P t)) (slash γ P) s := by
  unfold bare slash
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro i _
  exact (vary_deriv D P s i).const_mul (γ i)

theorem abelian_contact (e : ℝ) (h : ∀ i, Commute (P i) (Q i)) :
    mixed (insertion e P) (insertion e Q) = (2*(e:ℂ)^2) • (∑ i, P i * Q i) := by
  rw [mixed,←Finset.sum_neg_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [insertion,smul_mul_smul,←(h i).eq]
  rw [show Complex.I * (e:ℂ) * (Complex.I * e) = -(e:ℂ)^2 by
    rw [←sq,mul_pow,Complex.I_sq,neg_one_mul]]
  module

theorem half_deriv {X Y : ℂ → A} {U V : A} {s : ℂ}
    (hx : HasDerivAt X U s) (hy : HasDerivAt Y V s) :
    HasDerivAt (fun t => half (X t) (Y t)) (half U (Y s) + half (X s) V) s := by
  convert ((hx.mul hy).add (hy.mul hx)).const_smul (2:ℂ)⁻¹ using 1
  simp only [half,smul_add,add_comm,add_left_comm,add_assoc]

end UV.SectorPlane.Trial
