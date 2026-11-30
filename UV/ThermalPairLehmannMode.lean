import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Scalar Fourier integrals of an ordered Gibbs pair. The formulas remain
regular at zero gap whenever the bosonic carrier frequency is nonzero. -/
noncomputable section
open Real MeasureTheory
namespace UV.ThermalPair

private theorem ordered_real_mode {β ν : ℝ} (Ei Ej Z r s : ℝ) (hν : ν≠0)
    (hc : cos (ν*β)=1) (hs : sin (ν*β)=0) :
    (∫ τ in (0:ℝ)..β, exp (-(β-τ)*Ei-τ*Ej)/Z*(r*cos (ν*τ)+s*sin (ν*τ))) =
      (exp (-β*Ei)-exp (-β*Ej))/Z*((Ej-Ei)*r+ν*s)/(ν^2+(Ej-Ei)^2) := by
  by_cases hZ : Z=0
  · simp [hZ]
  let D := ν^2+(Ej-Ei)^2
  have hD : D≠0 := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hν) (sq_nonneg _)).ne'
  let b := (Ei-Ej)*r-ν*s
  let c := ν*r+(Ei-Ej)*s
  let F := fun t : ℝ => exp (-(β-t)*Ei-t*Ej)/Z*(b*cos (ν*t)+c*sin (ν*t))/D
  have hd (t : ℝ) : HasDerivAt F
      (exp (-(β-t)*Ei-t*Ej)/Z*(r*cos (ν*t)+s*sin (ν*t))) t := by
    have he : HasDerivAt (fun w : ℝ => -(β-w)*Ei-w*Ej) (Ei-Ej) t := by
      convert ((((hasDerivAt_const t β).sub (hasDerivAt_id t)).neg.mul_const Ei).sub
        ((hasDerivAt_id t).mul_const Ej)) using 1
      ring
    have hf : HasDerivAt (fun w : ℝ => ν*w) ν t := by
      simpa only [mul_one] using (hasDerivAt_id t).const_mul ν
    convert (((he.exp.div_const Z).mul ((hf.cos.const_mul b).add (hf.sin.const_mul c))).div_const D)
      using 1
    dsimp only [Pi.add_apply,Pi.mul_apply,b,c]
    field_simp [hD,hZ]
    dsimp only [D]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  dsimp only [F,b,c,D]
  simp only [hc,hs,mul_one,mul_zero,add_zero,sub_self,neg_zero,zero_mul,zero_sub,sub_zero,
    Real.cos_zero,Real.sin_zero,neg_mul]
  ring

/-- Cosine coefficient of one ordered pair at any nonzero periodic carrier. -/
theorem ordered_cosine_mode {β ν : ℝ} (Ei Ej Z : ℝ) (hν : ν ≠ 0)
    (hc : Real.cos (ν*β)=1) (hs : Real.sin (ν*β)=0) :
    (∫ τ in (0:ℝ)..β, Real.exp (-(β-τ)*Ei-τ*Ej)/Z * Real.cos (ν*τ)) =
      (Real.exp (-β*Ei)-Real.exp (-β*Ej))/Z * (Ej-Ei)/(ν^2+(Ej-Ei)^2) := by
  simpa using ordered_real_mode Ei Ej Z 1 0 hν hc hs

/-- Sine coefficient with the positive-frequency Fourier convention. It
changes sign under reversal of the two states. -/
theorem ordered_sine_mode {β ν : ℝ} (Ei Ej Z : ℝ) (hν : ν ≠ 0)
    (hc : Real.cos (ν*β)=1) (hs : Real.sin (ν*β)=0) :
    (∫ τ in (0:ℝ)..β, Real.exp (-(β-τ)*Ei-τ*Ej)/Z * Real.sin (ν*τ)) =
      (Real.exp (-β*Ei)-Real.exp (-β*Ej))/Z * ν/(ν^2+(Ej-Ei)^2) := by
  simpa using ordered_real_mode Ei Ej Z 0 1 hν hc hs

/-- Endpoint periodicity at the positive bosonic Matsubara frequencies,
in the indexing used by the photon moment theorems. -/
theorem positive_matsubara_endpoints {β : ℝ} (hβ : 0<β) (n : ℕ) :
    let ν := (2*Real.pi/β)*((n:ℝ)+1)
    0<ν ∧ Real.cos (ν*β)=1 ∧ Real.sin (ν*β)=0 := by
  intro ν
  have angle : ν*β=(n+1:ℕ)*(2*π) := by dsimp only [ν]; push_cast; field_simp
  refine ⟨by dsimp [ν]; positivity,?_,?_⟩
  · rw [angle,cos_nat_mul_two_pi]
  · rw [angle]
    simpa using Real.sin_nat_mul_two_pi_sub 0 (n+1)

/-- The two directions of a Hermitian trace pair share the squared matrix
element w. Their cosine coefficients add and their sine coefficients cancel.
This formula gives zero for degenerate states at every nonzero carrier. -/
theorem ordered_trace_pair {β ν : ℝ} (Ei Ej Z w : ℝ) (hν : ν ≠ 0)
    (hc : cos (ν*β)=1) (hs : sin (ν*β)=0) :
    let row := fun a b τ : ℝ => exp (-(β-τ)*a-τ*b)/Z
    w*((∫ τ in (0:ℝ)..β, row Ei Ej τ*cos (ν*τ))+
       (∫ τ in (0:ℝ)..β, row Ej Ei τ*cos (ν*τ))) =
      (2*(Ej-Ei)*(exp (-β*Ei)-exp (-β*Ej))/Z*w)/(ν^2+(Ej-Ei)^2) ∧
    w*((∫ τ in (0:ℝ)..β, row Ei Ej τ*sin (ν*τ))+
       (∫ τ in (0:ℝ)..β, row Ej Ei τ*sin (ν*τ)))=0 := by
  dsimp only
  rw [ordered_cosine_mode _ _ _ hν hc hs,ordered_cosine_mode _ _ _ hν hc hs,
    ordered_sine_mode _ _ _ hν hc hs,ordered_sine_mode _ _ _ hν hc hs]
  rw [show (Ei-Ej)^2=(Ej-Ei)^2 by ring]
  constructor <;> ring

/-- A constant disconnected subtraction has zero Fourier coefficient at
the same nonzero carriers, in both real components. -/
theorem constant_ordered_mode {β ν : ℝ} (C : ℝ) (hν : ν ≠ 0)
    (hc : cos (ν*β)=1) (hs : sin (ν*β)=0) :
    (∫ τ in (0:ℝ)..β, C*cos (ν*τ))=0 ∧ (∫ τ in (0:ℝ)..β, C*sin (ν*τ))=0 := by
  have hcos : (∫ τ in (0:ℝ)..β, cos (ν*τ))=0 := by
    simpa using ordered_cosine_mode 0 0 1 hν hc hs
  have hsin : (∫ τ in (0:ℝ)..β, sin (ν*τ))=0 := by
    simpa using ordered_sine_mode 0 0 1 hν hc hs
  simp only [intervalIntegral.integral_const_mul,hcos,hsin,mul_zero,and_self]

end UV.ThermalPair
