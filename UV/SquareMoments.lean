import UV.ContinueOSGaussianStein

/-! Gaussian polynomial identities on one standard four-vector. The weighted averages are actual integrals under the independent coordinate law. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



abbrev V := Fin 4 → ℝ
abbrev Poly := MvPolynomial (Fin 4) ℝ
def dot (x y : V) := ∑ i,x i*y i
def radius (x : V) := dot x x
def standard := coordinateLaw (fun _ : Fin 4 => 1)

instance gaussian_prob : IsProbabilityMeasure standard := by
  letI h : IsProbabilityMeasure (sourceGaussian 1) := by
    rw [sourceGaussian,UV.ContinueCurvatureGaussian.sourceGaussianBase_eq_gaussianReal]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin 4 => sourceGaussian 1)))

def R : Poly := ∑ i,(X i)^2
def Y (a : V) : Poly := ∑ i,C (a i)*X i

theorem eR (x : V) : eval x R = radius x := by simp [R,radius,dot,sq]
theorem eY (a x : V) : eval x (Y a)=dot a x := by simp [Y,dot]
theorem dY (a : V) (i : Fin 4) : pderiv i (Y a) = C (a i) := by
  simp [Y,Pi.single_apply,mul_ite]
theorem dR (i : Fin 4) : pderiv i R=2*X i := by
  simp [R,Pi.single_apply,mul_ite]

def mean : Poly →ₗ[ℝ] ℝ where
  toFun p := ∫ z,eval z p ∂standard
  map_add' p q := by simp only [map_add];exact integral_add (osPolynomial_integrable _ p) (osPolynomial_integrable _ q)
  map_smul' t p := by simp [MvPolynomial.smul_eq_C_mul,integral_const_mul]

theorem mean_scale (r : ℝ) (p : Poly) : mean (C r*p)=r*mean p := by
  rw [←MvPolynomial.smul_eq_C_mul,map_smul,smul_eq_mul]

theorem mean_scalar (a : ℝ) : mean (C a)=a := by
  change (∫ x,eval x (C a) ∂standard)=_
  simp
theorem mean1 : mean 1=1 := by simpa using mean_scalar 1

theorem stein (i : Fin 4) (p : Poly) : mean (X i*p)=mean (pderiv i p) := by
  exact (osPolynomial_stein (fun _ => 1) (fun _ => zero_le_one) i p).trans (one_mul _)

theorem linear_stein (a : V) (p : Poly) : mean (Y a * p)=mean (∑ i,C (a i)*pderiv i p) := by
  simp only [Y,Finset.sum_mul,map_sum,mul_assoc,mean_scale,stein]

theorem radial_stein (p : Poly) :
    mean (R*p)=4*mean p + mean (∑ i,X i*pderiv i p) := by
  have hh (i : Fin 4) : mean (X i*(X i*p)) = mean (pderiv i (X i*p)) := stein i _
  simp only [R,sq,Finset.sum_mul,mul_assoc,map_sum,hh]
  simp [Finset.sum_add_distrib,add_comm]

end UV.ClosedSquare
