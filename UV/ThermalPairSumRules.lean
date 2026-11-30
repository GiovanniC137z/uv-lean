import UV.ThermalPairTransitions

/-! Gibbs contact sum rules in squared transition energy. Pairing both
orientations before taking the trace produces the difference of Gibbs
weights and removes equal-energy terms, including degenerate eigenstates. -/
noncomputable section
namespace UV.ThermalPair
open Real Set MeasureTheory
open scoped ENNReal

variable {ι : Type*}

/-- An absolutely summable signed matrix trace can be collected over strictly
upward transitions whenever its equal-energy terms vanish. -/
theorem upward_trace (E : ι → ℝ) (f : ι × ι → ℝ) (hf : Summable f)
    (hzero : ∀ i j, E i = E j → f (i,j) = 0) :
    (∑' p, f p) = ∑' z : Upward E, (f z.val + f z.val.swap) := by
  classical
  let U : Set (ι × ι) := {p | E p.1 < E p.2}
  let reverse := fun p : ι × ι => f p.swap
  have h₁ := hf.indicator U
  have h₂ := hf.prod_symm.indicator U
  have hpair (p : ι × ι) : f p = U.indicator f p + U.indicator reverse p.swap := by
    rcases p with ⟨i,j⟩
    rcases lt_trichotomy (E i) (E j) with hij | hij | hij
    · simp [Set.indicator,U,reverse,hij,hij.asymm]
    · simp [Set.indicator,U,reverse,hij,hzero i j hij]
    · simp [Set.indicator,U,reverse,hij,hij.asymm]
  calc
    _ = ∑' p, (U.indicator f p + U.indicator reverse p.swap) := tsum_congr hpair
    _ = (∑' p, U.indicator f p) + ∑' p : ι × ι, U.indicator reverse p.swap := h₁.tsum_add h₂.prod_symm
    _ = (∑' z : U, f z.val) + ∑' z : U, reverse z.val := by
      rw [tsum_subtype,tsum_subtype]
      exact congrArg ((∑' p, U.indicator f p) + ·) ((Equiv.prodComm ι ι).tsum_eq (U.indicator reverse))
    _ = _ := ((hf.subtype U).tsum_add (hf.prod_symm.subtype U)).symm

/-- The signed contribution of an oriented energy pair to the Gibbs trace of
the double commutator, with n extra powers of squared transition energy. -/
def contactEntry (β Z : ℝ) (E : ι → ℝ) (A : ι → ι → ℂ) (n : ℕ) (p : ι × ι) :=
  let Δ := E p.2-E p.1
  (exp (-β*E p.1)/Z)*(2*Δ*‖A p.1 p.2‖^2)*(Δ^2)^n

/-- Every absolutely summable energy-weighted contact has exactly the
corresponding moment of the nonstatic Lehmann spectral measure. -/
theorem gibbs_contact_moment {β Z : ℝ} (hb : 0<β) (hz : 0<Z) (E : ι → ℝ)
    (A : ι → ι → ℂ) (hA : ∀ i j, ‖A j i‖ = ‖A i j‖) (n : ℕ)
    (hs : Summable (contactEntry β Z E A n)) :
    (∫⁻ s, ENNReal.ofReal (s^n) ∂gibbsSpectrum β Z E A) =
      ENNReal.ofReal (∑' p, contactEntry β Z E A n p) := by
  let f := contactEntry β Z E A n
  let U : Set (ι × ι) := {p | E p.1 < E p.2}
  have pair (z : Upward E) : f z.val + f z.val.swap =
      (gibbsFactor β Z z*‖A z.val.1 z.val.2‖^2)*(gap z^2)^n := by
    dsimp [f,contactEntry,gibbsFactor,gap]
    rw [hA z.val.1 z.val.2,show (E z.val.1 - E z.val.2)^2 =
      (E z.val.2 - E z.val.1)^2 by ring]
    ring
  have pos (z : Upward E) : 0 ≤ f z.val + f z.val.swap := by
    rw [pair]
    exact mul_nonneg (mul_nonneg (gibbs_factor_pos hb hz z).le (sq_nonneg _)) (pow_nonneg (sq_nonneg _) _)
  rw [upward_trace E f hs (fun i j h => by simp [f,contactEntry,h]),
    ENNReal.ofReal_tsum_of_nonneg pos ((hs.subtype U).add (hs.prod_symm.subtype U))]
  simp only [gibbsSpectrum,lintegral_sum_measure,lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
  apply tsum_congr; intro z
  rw [pair,ENNReal.ofReal_mul (mul_nonneg (gibbs_factor_pos hb hz z).le (sq_nonneg _))]

/-- The zeroth and first moments of the same measure follow from the
normalized oscillator position and momentum contacts. -/
theorem gibbs_contact_sum_rules {β Z k : ℝ} (hb : 0<β) (hz : 0<Z) (E : ι → ℝ)
    (A : ι → ι → ℂ) (hA : ∀ i j, ‖A j i‖ = ‖A i j‖)
    (hs₀ : Summable (contactEntry β Z E A 0)) (hs₁ : Summable (contactEntry β Z E A 1))
    (h₀ : (∑' p, contactEntry β Z E A 0 p)=1)
    (h₁ : (∑' p, contactEntry β Z E A 1 p)=k^2) :
    gibbsSpectrum β Z E A univ = 1 ∧
      (∫⁻ s, ENNReal.ofReal s ∂gibbsSpectrum β Z E A) = ENNReal.ofReal (k^2) := by
  constructor
  · simpa [h₀] using gibbs_contact_moment hb hz E A hA 0 hs₀
  · simpa [h₁] using gibbs_contact_moment hb hz E A hA 1 hs₁

end UV.ThermalPair
