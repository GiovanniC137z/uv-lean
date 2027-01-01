import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Open-line two-source difference. Work with the bounded resolvent G at
the common streaming mass. Only the change of the charged operator must
act boundedly, so its unperturbed generator need not be a bounded operator.
All products keep their order. The external linear readout may depend on
both probes but stays fixed when differentiating the streaming mass. -/

noncomputable section
namespace UV.AngularWilson
open Filter
open scoped Topology

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Resolvent of D₀+V in terms of the bounded inverse G of D₀. -/
def perturbed (G V : R) := G * Ring.inverse (1 + V * G)

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
@[simp] theorem perturbed_zero (G : R) : perturbed G 0 = G := by
  simp [perturbed,Ring.inverse_one]

private theorem inverse_derivative {f : ℝ → R} {x : ℝ} {f' : R} (h : HasDerivAt f f' x)
    (hu : IsUnit (f x)) : HasDerivAt (fun y => Ring.inverse (f y))
      (-(Ring.inverse (f x) * f' * Ring.inverse (f x))) x := by
  have hj := hasFDerivAt_ringInverse (𝕜:=ℝ) hu.unit
  rw [← Ring.inverse_unit, hu.unit_spec] at hj
  exact (HasFDerivAt.comp_hasDerivAt x hj h).congr_deriv (by
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply])

theorem perturbed_derivative (G : R) {f : ℝ → R} {x : ℝ} {f' : R}
    (h : HasDerivAt f f' x) (hu : IsUnit (1 + f x * G)) :
    HasDerivAt (fun y => perturbed G (f y)) (-(perturbed G (f x) * f' * perturbed G (f x))) x := by
  have hj := inverse_derivative ((h.mul_const G).const_add 1) hu
  apply (hj.const_mul G).congr_deriv
  simp only [perturbed,mul_neg,mul_assoc]

/-- Actual mixed derivative data, in source order t then u. -/
structure Jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : ℝ → ℝ → F) (v w b : F) : Prop where
  inner : ∀ᶠ u in 𝓝 (0:ℝ), DifferentiableAt ℝ (fun t => V t u) 0
  dt : HasDerivAt (fun t => V t 0) v 0
  du : HasDerivAt (V 0) w 0
  mixed : HasDerivAt (fun u => deriv (fun t => V t u) 0) b 0

def mixed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : ℝ → ℝ → F) : F := deriv (fun u => deriv (fun t => V t u) 0) 0

private theorem inverse_jet (G : R) {V : ℝ → ℝ → R} {v w b : R} (h : Jet V v w b)
    (h0 : V 0 0 = 0) :
    Jet (fun t u => perturbed G (V t u)) (-(G*v*G)) (-(G*w*G))
      (-((-(G*w*G)*v + G*b)*G + G*v*(-(G*w*G)))) := by
  have ho : ∀ᶠ u in 𝓝 (0:ℝ), IsUnit (1+V 0 u*G) := by
    have hc : ContinuousAt (fun u => 1 + V 0 u * G) 0 := continuousAt_const.add (h.du.continuousAt.mul continuousAt_const)
    exact hc (Units.isOpen.mem_nhds (by simp [h0]))
  have h₀ := (perturbed_derivative G h.dt (by simp [h0]))
  have h₁ := (perturbed_derivative G h.du (by simp [h0]))
  rw [h0,perturbed_zero] at h₀ h₁
  refine ⟨?_,h₀,h₁,?_⟩
  · filter_upwards [ho,h.inner] with u hu hs using
      (perturbed_derivative G hs.hasDerivAt hu).differentiableAt
  · have h₂ := HasDerivAt.fun_neg ((h₁.fun_mul h.mixed).fun_mul h₁)
    rw [h0,perturbed_zero,h.dt.deriv] at h₂
    apply HasDerivAt.congr_of_eventuallyEq h₂
    filter_upwards [ho,h.inner] with u hu hs
    exact (perturbed_derivative G hs.hasDerivAt hu).deriv


omit [CompleteSpace R] in
private theorem mixed_readout {V : ℝ → ℝ → R} {v w b : R} (h : Jet V v w b)
    {L : ℝ → ℝ → R →L[ℝ] E} {l m n : R →L[ℝ] E} (hl : Jet L l m n) :
    mixed (fun t u => L t u (V t u)) =
      n (V 0 0) + l w + (m v + L 0 0 b) := by
  have hd := (hl.mixed.clm_apply h.du).add (hl.du.clm_apply h.mixed)
  rw [hl.dt.deriv,h.dt.deriv] at hd
  unfold mixed
  apply HasDerivAt.deriv
  apply HasDerivAt.congr_of_eventuallyEq hd
  filter_upwards [h.inner,hl.inner] with u hv hu
  exact (hu.hasDerivAt.clm_apply hv.hasDerivAt).deriv

/-- The mass derivative holds the endpoint maps fixed. -/
theorem mass_derivative (G : R) (L : R →L[ℝ] E) :
    HasDerivAt (fun h : ℝ => L (perturbed G (h • (1:R)))) (L (-(G*G))) 0 := by
  have d := perturbed_derivative G ((hasDerivAt_id' (0:ℝ)).smul_const (1:R)) (by simp)
  simpa only [one_smul,zero_smul,perturbed_zero,mul_one,Function.comp_def] using
    (L.hasFDerivAt.comp_hasDerivAt 0 d)

/-- Mixed contact response for the two opposite probes. Both operators have
the same streaming mass and the same first variations. The inserted mixed
vertex is the prescribed scalar times the identity. All endpoint derivatives
cancel, including the mixed endpoint term. -/
theorem open_contact (G : R) (rate e K : ℝ)
    {V W : ℝ → ℝ → R} {v w b : R}
    (hv0 : V 0 0 = 0) (hw0 : W 0 0 = 0)
    (hv : Jet V v w (b + (rate * e^2 * K) • (1:R))) (hw : Jet W v w b)
    {L : ℝ → ℝ → R →L[ℝ] E} {l m n : R →L[ℝ] E} (hl : Jet L l m n) :
    mixed (fun t u => L t u (perturbed G (V t u))) -
      mixed (fun t u => L t u (perturbed G (W t u))) =
      (rate * e^2 * K) • deriv (fun h : ℝ => L 0 0 (perturbed G (h • (1:R)))) 0 := by
  rw [mixed_readout (inverse_jet G hv hv0) hl, mixed_readout (inverse_jet G hw hw0) hl,
      hv0,hw0,(mass_derivative G (L 0 0)).deriv]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,map_neg,map_add,map_smul,
    smul_neg]
  abel

end UV.AngularWilson
