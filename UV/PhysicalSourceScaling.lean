import UV.LegendreBRST
import UV.AdditionalCarrierCalculus

/-! Ordered physical-source differentiation.  The source rescaling chain
rule is derived from its values on generators and then on the admitted
completion.  The rightmost derivative acts first throughout.  The complex
factor converting the ordinary logarithmic cumulants to W=-i log Z and
the independent carrier even/odd powers are evaluated explicitly. -/

noncomputable section

namespace UV

variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
  {σA : GradingInvolution A} {σB : GradingInvolution B}

def orderedSourceDifferential {I : Type*} (D : I → A →ₗ[ℚ] A) : List I → A → A
  | [], f => f
  | i :: rest, f => D i (orderedSourceDifferential D rest f)

theorem graded_derivative_inert_even_left {p : Bool} (D : GradedDerivative σA p)
    (v f : A) (hv : D.d v = 0) (heven : σA.parity v = v) :
    D.d (v * f) = v * D.d f := by
  rw [D.leibniz, hv, zero_mul, zero_add]
  cases p <;> simp [heven]

theorem ordered_source_derivative_inert_even_left
    {I : Type*} (ε : I → Bool) (D : ∀ i, GradedDerivative σA (ε i))
    (v f : A) (hv : ∀ i, (D i).d v = 0) (heven : σA.parity v = v)
    (word : List I) :
    orderedSourceDifferential (fun i => (D i).d) word (v * f) =
      v * orderedSourceDifferential (fun i => (D i).d) word f := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
      simp only [orderedSourceDifferential, ih]
      exact graded_derivative_inert_even_left (D i) v _ (hv i) heven

/-- The primitive input is only the source-coordinate rescaling rule on
algebra generators.  The functional chain rule is the conclusion. -/
theorem scaled_source_chain_rule_on_generators {p : Bool}
    (D : GradedDerivative σA p) (E : GradedDerivative σB p)
    (pull : A →ₐ[ℚ] B) (hpull : ∀ f, pull (σA.parity f) = σB.parity (pull f))
    (scale : B) (hcentral : ∀ f, Commute scale f) (generators : Set A)
    (hgen : ∀ f ∈ generators, E.d (pull f) = scale * pull (D.d f))
    {f : A} (hf : f ∈ Algebra.adjoin ℚ generators) :
    E.d (pull f) = scale * pull (D.d f) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact hgen f hf
  | algebraMap r => simp [gradedDerivative_algebraMap]
  | add f g _ _ hf hg => simp only [map_add, hf, hg, mul_add]
  | mul f g _ _ hf hg =>
      rw [map_mul, E.leibniz, hf, hg, D.leibniz, map_add, map_mul, map_mul, mul_add]
      cases p
      · simp only [Bool.false_eq_true, ite_false]
        rw [← mul_assoc (pull f), ← (hcentral (pull f)).eq]
        noncomm_ring
      · simp only [ite_true, hpull]
        rw [← mul_assoc (σB.parity (pull f)), ← (hcentral (σB.parity (pull f))).eq]
        noncomm_ring

theorem scaled_source_chain_rule_on_completion
    [TopologicalSpace A] [TopologicalSpace B] [T2Space B] [IsTopologicalRing B]
    {p : Bool} (D : GradedDerivative σA p) (E : GradedDerivative σB p)
    (pull : A →ₐ[ℚ] B) (hpull : ∀ f, pull (σA.parity f) = σB.parity (pull f))
    (scale : B) (hcentral : ∀ f, Commute scale f) (generators : Set A)
    (hgen : ∀ f ∈ generators, E.d (pull f) = scale * pull (D.d f))
    (hdense : Dense (Algebra.adjoin ℚ generators : Set A))
    (hD : Continuous D.d) (hE : Continuous E.d) (hPull : Continuous pull) (f : A) :
    E.d (pull f) = scale * pull (D.d f) := by
  exact congrFun (Continuous.ext_on hdense (hE.comp hPull)
    (continuous_const.mul (hPull.comp hD))
    (fun x hx => scaled_source_chain_rule_on_generators D E pull hpull scale hcentral generators hgen hx)) f

/-- Every graded sign is retained in the iterated source order.  The even
scalar rescaling contributes exactly one factor per derivative. -/
theorem ordered_source_scaling
    {I : Type*} (ε : I → Bool)
    (D : ∀ i, GradedDerivative σA (ε i)) (E : ∀ i, GradedDerivative σB (ε i))
    (pull : A →ₐ[ℚ] B) (scale : B)
    (hScale : σB.parity scale = scale) (hinert : ∀ i, (E i).d scale = 0)
    (hchain : ∀ i f, (E i).d (pull f) = scale * pull ((D i).d f))
    (word : List I) (f : A) :
    orderedSourceDifferential (fun i => (E i).d) word (pull f) =
      scale ^ word.length * pull (orderedSourceDifferential (fun i => (D i).d) word f) := by
  induction word with
  | nil => simp [orderedSourceDifferential]
  | cons i rest ih =>
      simp only [orderedSourceDifferential, ih, List.length_cons]
      rw [graded_derivative_inert_even_left (E i) (scale ^ rest.length) _
        (gradedDerivative_power_of_zero (E i) (hinert i) _)
        (by rw [map_pow, hScale]), hchain, ← mul_assoc, ← pow_succ]

/-- This scalar is exactly the printed i^(1-n) a^(-n), including n=0. -/
theorem physical_source_scalar_prefactor (a : ℂ) (ha : a ≠ 0) (n : ℕ) :
    (Complex.I ^ (1 - (n : ℤ)) * a ^ (-(n : ℤ))) *
      (-Complex.I * (Complex.I * a) ^ n) = 1 := by
  rw [zpow_sub₀ Complex.I_ne_zero, zpow_one, zpow_natCast,
    zpow_neg, zpow_natCast, mul_pow]
  have hi : Complex.I ^ n ≠ 0 := pow_ne_zero n Complex.I_ne_zero
  have han : a ^ n ≠ 0 := pow_ne_zero n ha
  field_simp
  simp [Complex.I_sq]

/-- The physical ordered cumulant identity for each full Grassmann-valued
character.  `K` is the ordinary logarithmic connected generator in unit
source coordinates; its ordered derivatives are the ordinary cumulants. -/
theorem physical_ordered_connected_derivatives
    [Algebra ℂ B] {I : Type*} (ε : I → Bool)
    (D : ∀ i, GradedDerivative σA (ε i)) (E : ∀ i, GradedDerivative σB (ε i))
    (pull : A →ₐ[ℚ] B) (a : ℂ) (ha : a ≠ 0)
    (hscalar : ∀ i z, (E i).d (algebraMap ℂ B z) = 0)
    (hparity : ∀ z, σB.parity (algebraMap ℂ B z) = algebraMap ℂ B z)
    (hchain : ∀ i f, (E i).d (pull f) =
      algebraMap ℂ B (Complex.I * a) * pull ((D i).d f))
    (word : List I) (K : A) :
    pull (orderedSourceDifferential (fun i => (D i).d) word K) =
      algebraMap ℂ B (Complex.I ^ (1 - (word.length : ℤ)) * a ^ (-(word.length : ℤ))) *
        orderedSourceDifferential (fun i => (E i).d) word
          (algebraMap ℂ B (-Complex.I) * pull K) := by
  rw [ordered_source_derivative_inert_even_left ε E _ _
      (fun i => hscalar i (-Complex.I)) (hparity _),
    ordered_source_scaling ε D E pull (algebraMap ℂ B (Complex.I * a))
      (hparity _) (fun i => hscalar i _) hchain,
    ← mul_assoc (algebraMap ℂ B (-Complex.I)), ← map_pow, ← map_mul,
    ← mul_assoc, ← map_mul, physical_source_scalar_prefactor a ha word.length,
    map_one, one_mul]

/-- The full ordered connected identity on a completed source algebra,
with the scaling chain rule proved from the primitive source generators. -/
theorem physical_ordered_connected_derivatives_from_generators
    [Algebra ℂ B] [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    [IsTopologicalRing B] {I : Type*} (ε : I → Bool)
    (D : ∀ i, GradedDerivative σA (ε i)) (E : ∀ i, GradedDerivative σB (ε i))
    (pull : A →ₐ[ℚ] B) (hpull : ∀ f, pull (σA.parity f) = σB.parity (pull f))
    (a : ℂ) (ha : a ≠ 0)
    (hscalar : ∀ i z, (E i).d (algebraMap ℂ B z) = 0)
    (hparity : ∀ z, σB.parity (algebraMap ℂ B z) = algebraMap ℂ B z)
    (generators : Set A)
    (hgen : ∀ i f, f ∈ generators → (E i).d (pull f) =
      algebraMap ℂ B (Complex.I * a) * pull ((D i).d f))
    (hdense : Dense (Algebra.adjoin ℚ generators : Set A))
    (hD : ∀ i, Continuous (D i).d) (hE : ∀ i, Continuous (E i).d)
    (hPull : Continuous pull) (word : List I) (K : A) :
    pull (orderedSourceDifferential (fun i => (D i).d) word K) =
      algebraMap ℂ B (Complex.I ^ (1 - (word.length : ℤ)) * a ^ (-(word.length : ℤ))) *
        orderedSourceDifferential (fun i => (E i).d) word
          (algebraMap ℂ B (-Complex.I) * pull K) := by
  apply physical_ordered_connected_derivatives ε D E pull a ha hscalar hparity
  intro i f
  exact scaled_source_chain_rule_on_completion (D i) (E i) pull hpull
    (algebraMap ℂ B (Complex.I * a)) (fun x => Algebra.commutes _ x) generators
    (hgen i) hdense (hD i) (hE i) hPull f

/-- The source-first odd source conversion is the actual Koszul minus. -/
theorem source_first_odd_coordinate_sign (hA : SupercommutativeGrading σA)
    (source field : A) (hs : σA.parity source = -source)
    (hf : σA.parity field = -field) : field * source = (-source) * field := by
  have h := hA.commute true field (by simpa [koszulSign] using hf) source
  simpa only [ite_true, hs] using h

/-- The source-unit inverse power in the two-character carrier. -/
theorem oqft_source_inverse_power (η : ℝ) (n : ℕ) :
    (Carrier.carrierInverse (Carrier.carrierScalar (η : ℂ) * Carrier.generator)) ^ n =
      Carrier.carrierScalar ((η : ℂ) ^ (-(n : ℤ))) * Carrier.generator ^ n := by
  apply Prod.ext
  · simp [Carrier.carrierInverse, Carrier.carrierScalar, Carrier.generator, zpow_neg]
  · change (((η : ℂ) * (-1))⁻¹) ^ n = (η : ℂ) ^ (-(n : ℤ)) * (-1) ^ n
    rw [mul_neg_one, inv_neg, neg_pow, zpow_neg, zpow_natCast, inv_pow, mul_comm]

theorem carrier_generator_even_power (n : ℕ) : Carrier.generator ^ (2 * n) = 1 := by
  rw [pow_mul]
  have h : Carrier.generator ^ 2 = 1 := by simpa only [pow_two] using Carrier.generator_sq
  rw [h, one_pow]

theorem carrier_generator_odd_power (n : ℕ) : Carrier.generator ^ (2 * n + 1) = Carrier.generator := by
  rw [pow_succ, carrier_generator_even_power, one_mul]

end UV
