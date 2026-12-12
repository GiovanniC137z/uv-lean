import UV.AdditionalBRSTAlgebra
import UV.CliffordWard
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The linear gauge on one canonical support. The derivative is left
odd, the gauge functional is minus the divergence, and the integrated
version uses a continuous differential on the coefficient space. -/
noncomputable section
open MeasureTheory
namespace UV.SectorPlane.Trial

abbrev Slots (A : Type*) := Fin 4 → A

section
variable {A : Type*} [Ring A] [Algebra ℚ A]
  {σ : GradingInvolution A} (s : GradedDerivative σ true)
  (d : Fin 4 → A →ₗ[ℚ] A)

def fixing (V : Slots A) := -(∑ μ, d μ (V μ))
def ghostKinetic (c : A) := -(∑ μ, d μ (d μ c))

theorem fixing_variation (V : Slots A) (c : A)
    (hv : ∀ μ, s.d (V μ) = -d μ c)
    (hd : ∀ μ, s.d (d μ (V μ)) = d μ (s.d (V μ))) :
    s.d (fixing d V) = -ghostKinetic d c := by
  simp only [fixing,ghostKinetic,map_neg,map_sum,hd,hv,Finset.sum_neg_distrib]

variable [Algebra ℝ A]

def fermion (barC B H : A) (ζ : ℝ) (V : Slots A) :=
  barC * H * (fixing d V - algebraMap ℝ A (ζ/2) * B)

def fixedDensity (barC c B H : A) (ζ : ℝ) (V : Slots A) :=
  B * H * fixing d V - algebraMap ℝ A (ζ/2) * (B * H * B) + barC * H * ghostKinetic d c

theorem gauge_density (barC c B H : A) (ζ : ℝ) (V : Slots A)
    (hv : ∀ μ, s.d (V μ) = -d μ c)
    (hd : ∀ μ, s.d (d μ (V μ)) = d μ (s.d (V μ)))
    (hb : s.d barC = B) (hp : σ.parity barC = -barC)
    (hH : s.d H = 0) (hPH : σ.parity H = H) (hB : s.d B = 0)
    (hz : s.d (algebraMap ℝ A (ζ/2)) = 0) :
    s.d (fermion d barC B H ζ V) = fixedDensity d barC c B H ζ V := by
  rw [fermion,hyper_gauge_fermion_expansion s _ _ _ _ ζ hb hp hH hPH hB hz,
    fixing_variation s d V c hv hd,mul_neg,sub_neg_eq_add]
  rfl

end

theorem gauge_integral {A X : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [Algebra ℚ A] [MeasurableSpace X] {σ : GradingInvolution A}
    (s : GradedDerivative σ true) (hs : Continuous s.d) (μ : Measure X)
    (d : X → Fin 4 → A →ₗ[ℚ] A) (barC c B H : X → A) (ζ : ℝ) (V : X → Slots A)
    (hv : ∀ x i, s.d (V x i) = -d x i (c x))
    (hd : ∀ x i, s.d (d x i (V x i)) = d x i (s.d (V x i)))
    (hb : ∀ x, s.d (barC x) = B x) (hp : ∀ x, σ.parity (barC x) = -barC x)
    (hH : ∀ x, s.d (H x) = 0) (hPH : ∀ x, σ.parity (H x) = H x)
    (hB : ∀ x, s.d (B x) = 0) (hz : s.d (algebraMap ℝ A (ζ/2)) = 0)
    (hi : Integrable (fun x => fermion (d x) (barC x) (B x) (H x) ζ (V x)) μ) :
    s.d (∫ x, fermion (d x) (barC x) (B x) (H x) ζ (V x) ∂μ) =
      ∫ x, fixedDensity (d x) (barC x) (c x) (B x) (H x) ζ (V x) ∂μ := by
  let T := s.d.toAddMonoidHom.toRealLinearMap hs
  refine (T.integral_comp_comm hi).symm.trans ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => gauge_density s (d x) _ _ _ _ _ _
    (hv x) (hd x) (hb x) (hp x) (hH x) (hPH x) (hB x) hz

end UV.SectorPlane.Trial
