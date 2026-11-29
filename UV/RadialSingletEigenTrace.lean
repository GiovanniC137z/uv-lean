import UV.ContinueCollarBumpSpectral
import UV.RadialSingletJensen

/-! Trace powers of a positive slot operator diagonal in a complete
orthonormal basis. The test vector need not be an eigenvector. -/

noncomputable section
open Real
open scoped InnerProductSpace ComplexConjugate
namespace UV.RadialSinglet

/-- Positive trace-class eigenvalue data imply the upper bound for every
integer power. The proof also establishes summability of that power. -/
theorem summable_eigen_powers {ι : Type*} {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (htr : Summable s) (j : ℕ) (hj : 0 < j) :
    Summable (fun i => (s i)^j) ∧ (∑' i, (s i)^j) ≤ (∑' i, s i)^j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let t := ∑' i, s i
  have hle (i : ι) : s i ≤ t := htr.le_tsum i (fun k _ => hs k)
  have bound (i : ι) : (s i)^(n+1) ≤ (s i)*t^n := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs i) (hle i) _) (hs i)
  have ht := htr.mul_right (t^n)
  have hp := Summable.of_nonneg_of_le (fun i => pow_nonneg (hs i) _) bound ht
  refine ⟨hp,(hp.tsum_le_tsum bound ht).trans_eq ?_⟩
  rw [tsum_mul_right, pow_succ']

/-- For a diagonal positive slot B the jth eigenvalue trace dominates
the jth power of the Rayleigh quotient of every actual unit vector. -/
theorem unit_rayleigh_le_trace_power {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (B : H →L[ℂ] H) (s : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i) (htr : Summable s)
    (j : ℕ) (hj : 0 < j) (v : H) (hv : ‖v‖=1)
    (hact : ∀ i, b.repr (B v) i = (s i : ℂ)*b.repr v i) :
    (⟪v,B v⟫_ℂ).re^j ≤ ∑' i, (s i)^j := by
  obtain ⟨hp,_⟩ := summable_eigen_powers hs htr j hj
  let S := ∑' i, (s i)^j
  have hS : 0 ≤ S := tsum_nonneg fun i => pow_nonneg (hs i) _
  let t := S ^ ((j : ℝ)⁻¹)
  have hle (i : ι) : s i ≤ t := by
    have he := hp.le_tsum i (fun k _ => pow_nonneg (hs k) j)
    have h := rpow_le_rpow (pow_nonneg (hs i) _) he (inv_nonneg.mpr (Nat.cast_nonneg j))
    rwa [pow_rpow_inv_natCast (hs i) hj.ne'] at h
  have hw := lp.hasSum_norm (p := 2) (by norm_num) (b.repr v)
  norm_num [b.repr.norm_map,hv] at hw
  have hinner := Complex.hasSum_re (b.hasSum_inner_mul_inner v (B v))
  have eqterm (i : ι) : (⟪v,b i⟫_ℂ * ⟪b i,B v⟫_ℂ).re = s i * ‖b.repr v i‖^2 := by
    rw [← b.repr_apply_apply,← inner_conj_symm,← b.repr_apply_apply,hact]
    rw [mul_left_comm,Complex.conj_mul']
    norm_cast
  simp only [eqterm] at hinner
  have hn : 0 ≤ (⟪v,B v⟫_ℂ).re := hinner.tsum_eq ▸ tsum_nonneg (fun i => mul_nonneg (hs i) (sq_nonneg _))
  have hbound := hinner.summable.tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)) (hw.mul_left t).summable
  rw [hinner.tsum_eq,(hw.mul_left t).tsum_eq] at hbound
  have h := pow_le_pow_left₀ hn (by simpa using hbound : (⟪v,B v⟫_ℂ).re ≤ t) j
  exact h.trans_eq (rpow_inv_natCast_pow hS hj.ne')

end UV.RadialSinglet
