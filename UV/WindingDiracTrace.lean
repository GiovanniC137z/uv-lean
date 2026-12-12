import UV.WindingDiracCoefficients

/-! The normalized one-fermion-loop trace. We use angular Fourier measure
for the loop, absorb the choice of normalization of the independent Fourier
profiles into those profiles, and use probability measure on the ordered
simplex. The factorial exactly removes that probability normalization. -/

noncomputable section
open MeasureTheory Real UV.MarkedRoot.OrderedAction UV.ExtendNativeHolonomy
open scoped ENNReal
namespace UV.ChargedWord

variable {E : Type} [NormedAddCommGroup E] (C : NormalCircle E) {r n : ℕ}

def normalization (r : ℕ) : ℂ :=
  ((-1)^r / ((r.factorial:ℝ) * (2*π)^4) * (C.length / (2 * √(4*π))) : ℝ)

def duration (r : ℕ) (w : ℤ) (t θ : ℝ) : ℂ :=
  (( (-t)^r / ((r.factorial:ℝ) * (2*π)^4) *
     (exp (-(C.mass^2*t)) / (2*t) * (C.length / √(4*π*t))) : ℝ) : ℂ) *
    windingNormalHeatTerm C t θ w

theorem normalized_duration (r : ℕ) (w : ℤ) (t θ : ℝ) (ht : 0 < t) :
    duration C r w t θ = normalization C r * proper C r w t θ := by
  rw [normalization, Complex.ofReal_mul, mul_assoc, proper_normalization C r w ht θ,
      ← mul_assoc, ← Complex.ofReal_mul, duration, neg_eq_neg_one_mul t, mul_pow]
  congr 2
  ring

theorem duration_derivative (r d : ℕ) (w : ℤ) (t : ℝ) (z : ℂ) (θ : ℝ) (ht : 0<t) :
    iteratedDeriv d (fun y => duration C r w t y * z) θ =
      ((w:ℂ)*Complex.I)^d * (proper C r w t θ * (normalization C r * z)) := by
  let c := normalization C r * ((t ^ ((r:ℝ)-3/2) * exp (-(C.mass^2*t)) : ℝ) : ℂ) * z
  have he : (fun y => duration C r w t y * z) = fun y => c * windingNormalHeatTerm C t y w := by
    funext y
    rw [normalized_duration C r w t y ht, proper]
    unfold c
    ring
  rw [he, phase_derivative, proper]
  unfold c
  ring

def loopDensity (u : Axes (n+1)) (f : Profiles (n+1)) (θ : ℝ) (d : ℕ)
    (y : Variables r (Wave n)) : ℂ :=
  let (w,t,s,x,k) := y
  let q := momentumExteriorTransfers x
  if w = 0 then 0 else iteratedDeriv d (fun y => duration C r w t y *
    (fields f q * MvPolynomial.coeff (order (n+1))
      (series u q t (fraction s) k (fun _ => 1)))) θ

/-- The complete polarized trace at a fixed insertion count, with all
ordered contacts summed, is absolutely integrable for every derivative. -/
theorem loop_integrable (u : Axes (n+1)) (f : Profiles (n+1)) (θ : ℝ) (d r : ℕ) :
    Integrable (loopDensity C u f θ d) (law r volume) := by
  classical
  let G := fun v : Fin r → Block (n+1) =>
    marked C u v (momentumExteriorTransfers (n := n)) (normalization C r)
      (fun x => fields f (momentumExteriorTransfers x)) θ d
  apply (integrable_finset_sum (Finset.univ.filter multilinear)
    (f := G) (fun v _ => charged_coefficient C u v _ f θ d)).congr
  have ht : ∀ᵐ y ∂law r (volume : Measure (Wave n)), 0 < y.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
  filter_upwards [ht] with ⟨w,t,s,x,k⟩ ht
  change 0 < t at ht
  simp only [loopDensity, G, marked, integrand]
  by_cases hw : w = 0
  · simp [hw]
  rw [if_neg hw, duration_derivative C r d w t _ θ ht, polarized_trace]
  simp only [if_neg hw, ← Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end UV.ChargedWord
