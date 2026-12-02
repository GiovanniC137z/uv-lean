import UV.PrincipalSqrt
import UV.AdditionalCarrierCalculus

/-! Actual principal-square-root rim limits and stable-half directed kernels.
The hypotheses describe paths and their side of the cut, not their limits
after applying the square root. -/

noncomputable section
open Filter Set Complex
open scoped Topology ComplexConjugate

namespace UV

theorem principalSqrt_tendsto_lower {ι : Type*} {l : Filter ι}
    {f : ι → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hf : Tendsto f l (𝓝 (-(s : ℂ)))) (him : ∀ᶠ i in l, (f i).im < 0) :
    Tendsto (fun i => principalSqrt (f i)) l
      (𝓝 (-Complex.I * (Real.sqrt s : ℂ))) := by
  let g : ℂ → ℂ := fun z =>
    (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) -
      Complex.I * (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have he : ∀ᶠ i in l, principalSqrt (f i) = g (f i) := by
    filter_upwards [him] with i hi
    apply Complex.ext
    · simp [g, principalSqrt_re]
    · simp [g, principalSqrt, Complex.cpow_inv_two_im_eq_neg_sqrt hi]
  have hz : g (-(s : ℂ)) = -Complex.I * (Real.sqrt s : ℂ) := by
    simp only [g, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
      Complex.neg_re, Complex.ofReal_re]
    rw [show (s + -s) / 2 = 0 by ring, show (s - -s) / 2 = s by ring]
    simp
  rw [← hz]
  exact ((hg.tendsto _).comp hf).congr' (he.mono fun _ h => h.symm)

theorem principalSqrt_tendsto_upper {ι : Type*} {l : Filter ι}
    {f : ι → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hf : Tendsto f l (𝓝 (-(s : ℂ)))) (him : ∀ᶠ i in l, 0 ≤ (f i).im) :
    Tendsto (fun i => principalSqrt (f i)) l
      (𝓝 (Complex.I * (Real.sqrt s : ℂ))) := by
  let g : ℂ → ℂ := fun z =>
    (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) +
      Complex.I * (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have he : ∀ᶠ i in l, principalSqrt (f i) = g (f i) := by
    filter_upwards [him] with i hi
    apply Complex.ext
    · simp [g, principalSqrt_re]
    · simp [g, principalSqrt, Complex.cpow_inv_two_im_eq_sqrt hi]
  have hz : g (-(s : ℂ)) = Complex.I * (Real.sqrt s : ℂ) := by
    simp only [g, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
      Complex.neg_re, Complex.ofReal_re]
    rw [show (s + -s) / 2 = 0 by ring, show (s - -s) / 2 = s by ring]
    simp
  rw [← hz]
  exact ((hg.tendsto _).comp hf).congr' (he.mono fun _ h => h.symm)

theorem principalSqrt_directed_rim {s η : ℝ} (hs : 0 ≤ s) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => principalSqrt (-((s : ℂ) + Complex.I * (η * ε : ℝ))))
      (𝓝[>] 0) (𝓝 (-Complex.I * (η * Real.sqrt s : ℝ))) := by
  have ht : Tendsto (fun ε : ℝ => -((s : ℂ) + Complex.I * (η * ε : ℝ)))
      (𝓝[>] 0) (𝓝 (-(s : ℂ))) := by
    have hc : Continuous (fun ε : ℝ => -((s : ℂ) + Complex.I * (η * ε : ℝ))) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rcases (sq_eq_one_iff).mp hη with h | h
  · subst η
    simp only [one_mul] at *
    apply principalSqrt_tendsto_lower hs ht
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa using neg_neg_of_pos (show 0 < ε from hε)
  · subst η
    simp only [neg_one_mul] at *
    have hh := principalSqrt_tendsto_upper hs ht
      (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ (-((s : ℂ) + Complex.I * (-ε : ℝ))).im from by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        simpa using (show 0 ≤ ε from le_of_lt hε))
    simpa using hh

theorem stable_half_coefficient_rim (a : ℝ) {s η : ℝ}
    (hs : 0 ≤ s) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => Complex.exp (-(a : ℂ) *
      principalSqrt (-((s : ℂ) + Complex.I * (η * ε : ℝ)))))
      (𝓝[>] 0) (𝓝 (Complex.exp (Complex.I * (η * a * Real.sqrt s : ℝ)))) := by
  have h := (Complex.continuous_exp.tendsto _).comp
    ((principalSqrt_directed_rim hs hη).const_mul (-(a : ℂ)))
  convert h using 1
  congr 2
  push_cast
  ring

theorem stable_half_coefficient_phase (a s : ℝ) {η : ℝ} (hη : η ^ 2 = 1) :
    Complex.exp (Complex.I * (η * a * Real.sqrt s : ℝ)) =
      (Real.cos (a * Real.sqrt s) : ℂ) +
        Complex.I * (η * Real.sin (a * Real.sqrt s) : ℝ) := by
  rcases (sq_eq_one_iff).mp hη with h | h
  · subst η
    simp only [one_mul]
    rw [mul_comm, Complex.exp_mul_I]
    simp [mul_comm]
  · subst η
    simp only [neg_mul, Complex.ofReal_neg]
    rw [mul_comm, Complex.exp_mul_I]
    simp [mul_comm]

theorem directedEmbedding_continuous : Continuous Carrier.directedEmbedding := by
  change Continuous (fun z : ℂ => (z, conj z))
  exact continuous_id.prodMk Complex.continuous_conj

/-- Both characters of the actual directed stable coefficient converge; the
second character is the conjugate of the first before and after the limit. -/
theorem stable_half_directed_rim (a : ℝ) {s η : ℝ}
    (hs : 0 ≤ s) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => Carrier.directedEmbedding
      (Complex.exp (-(a : ℂ) * principalSqrt
        (-((s : ℂ) + Complex.I * (η * ε : ℝ)))))) (𝓝[>] 0)
      (𝓝 (Carrier.carrierScalar (Real.cos (a * Real.sqrt s) : ℂ) +
        Carrier.carrierScalar (Complex.I * (η * Real.sin (a * Real.sqrt s) : ℝ)) *
          Carrier.generator)) := by
  have ht := (directedEmbedding_continuous.tendsto _).comp
    (stable_half_coefficient_rim a hs hη)
  rw [stable_half_coefficient_phase a s hη] at ht
  convert ht using 1
  congr 1
  apply Prod.ext <;> apply Complex.ext <;>
    simp [Carrier.directedEmbedding, Carrier.carrierScalar, Carrier.generator,
      -Complex.ofReal_mul]

end UV
