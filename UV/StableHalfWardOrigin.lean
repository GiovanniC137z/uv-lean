import UV.GeneralSoftWard
import UV.KernelRayRefinements

/-! The bounded directional cusp at zero for the actual stable-half
inverse propagator. The Ward identity itself determines the limit and
rules out joint continuity for positive fermion mass. -/

noncomputable section
open Filter Set
open scoped Topology BigOperators

namespace UV

variable {ι A : Type*} [Fintype ι] [NormedRing A] [NormedAlgebra ℂ A]

theorem stableHalf_inverse_on_positive_ray (a : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (kernel a 0 (R ^ 2))⁻¹ = Real.exp (a * R) := by
  rw [inverse_kernel_eq_exp]
  simp [depthProfile, Real.sqrt_sq hR]

theorem stableHalf_radial_ward_value (γ : ι → A) (a m : ℝ)
    (Γ : ι → (ι → ℝ) → (ι → ℝ) → A)
    (hward : ∀ p' p, (∑ i, ((p' i - p i : ℝ) : ℂ) • Γ i p' p) =
      cliffordInverseSymbol γ (kernel a 0) m p' - cliffordInverseSymbol γ (kernel a 0) m p)
    (n : ι → ℝ) (hn : ∑ i, n i ^ 2 = 1) {R : ℝ} (hR : 0 < R) :
    (∑ i, (n i : ℂ) • Γ i (fun j => R * n j) 0) =
      wardRadialSymbol (cliffordSlash γ n) (Real.exp (a * R))
        (m * (Real.exp (a * R) - 1) / R) := by
  have hh := full_ward_radial_identity γ (kernel a 0) m Γ hward n hn R
  have he := radial_ward_forces_symbol hR hh
  simpa only [stableHalf_inverse_on_positive_ray a hR.le,
    kernel_zero (le_refl (0 : ℝ)), inv_one] using he

theorem stableHalf_exp_quotient_limit (a : ℝ) :
    Tendsto (fun R : ℝ => (Real.exp (a * R) - 1) / R) (𝓝[>] 0) (𝓝 a) := by
  have hd : HasDerivAt (fun R : ℝ => Real.exp (a * R)) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).exp
  have hh := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)
  convert hh using 1
  funext R
  simp [slope_def_field]

theorem stableHalf_ward_origin_limit (γ : ι → A) (a m : ℝ)
    (Γ : ι → (ι → ℝ) → (ι → ℝ) → A)
    (hward : ∀ p' p, (∑ i, ((p' i - p i : ℝ) : ℂ) • Γ i p' p) =
      cliffordInverseSymbol γ (kernel a 0) m p' - cliffordInverseSymbol γ (kernel a 0) m p)
    (n : ι → ℝ) (hn : ∑ i, n i ^ 2 = 1) :
    Tendsto (fun R : ℝ => ∑ i, (n i : ℂ) • Γ i (fun j => R * n j) 0)
      (𝓝[>] 0) (𝓝 (Complex.I • cliffordSlash γ n + ((a * m : ℝ) : ℂ) • (1 : A))) := by
  have hE : Tendsto (fun R : ℝ => Real.exp (a * R)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun R : ℝ => Real.exp (a * R)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hQ : Tendsto (fun R : ℝ => m * (Real.exp (a * R) - 1) / R)
      (𝓝[>] 0) (𝓝 (a * m)) := by
    simpa only [mul_div_assoc, mul_comm m a] using (stableHalf_exp_quotient_limit a).const_mul m
  have hleft := ((tendsto_const_nhds (x := Complex.I)).mul
    (Complex.continuous_ofReal.tendsto 1 |>.comp hE)).smul
    (tendsto_const_nhds (x := cliffordSlash γ n))
  have hright := (Complex.continuous_ofReal.tendsto (a * m) |>.comp hQ).smul
    (tendsto_const_nhds (x := (1 : A)))
  have hh : Tendsto (fun R : ℝ => wardRadialSymbol (cliffordSlash γ n)
      (Real.exp (a * R)) (m * (Real.exp (a * R) - 1) / R)) (𝓝[>] 0)
      (𝓝 (Complex.I • cliffordSlash γ n + ((a * m : ℝ) : ℂ) • (1 : A))) := by
    simpa only [wardRadialSymbol, Complex.ofReal_one, mul_one] using hleft.add hright
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact (stableHalf_radial_ward_value γ a m Γ hward n hn hR).symm

theorem stableHalf_ward_not_jointly_continuous [NormOneClass A]
    (γ : ι → A) {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (Γ : ι → (ι → ℝ) → (ι → ℝ) → A)
    (hward : ∀ p' p, (∑ i, ((p' i - p i : ℝ) : ℂ) • Γ i p' p) =
      cliffordInverseSymbol γ (kernel a 0) m p' - cliffordInverseSymbol γ (kernel a 0) m p)
    (n : ι → ℝ) (hn : ∑ i, n i ^ 2 = 1) :
    ¬ ∀ i, ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) => Γ i q.1 q.2) (0, 0) := by
  intro hc
  have hval (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
      (∑ i, (v i : ℂ) • Γ i 0 0) =
        Complex.I • cliffordSlash γ v + ((a * m : ℝ) : ℂ) • (1 : A) := by
    have hcont : ContinuousAt
        (fun R : ℝ => ∑ i, (v i : ℂ) • Γ i (fun j => R * v j) 0) 0 := by
      apply tendsto_finset_sum
      intro i _
      have hp : ContinuousAt (fun R : ℝ => ((fun j => R * v j), (0 : ι → ℝ))) 0 := by
        fun_prop
      have hi : ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) => Γ i q.1 q.2)
          ((fun j => 0 * v j), 0) := by simpa using hc i
      have hh : ContinuousAt (fun R : ℝ => Γ i (fun j => R * v j) 0) 0 :=
        hi.tendsto.comp hp.tendsto
      exact (hh.const_smul (v i : ℂ)).tendsto
    have he := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (stableHalf_ward_origin_limit γ a m Γ hward v hv)
    simpa only [zero_mul] using he
  have hnneg : ∑ i, (-n i) ^ 2 = 1 := by simpa only [neg_sq] using hn
  have hadd := congrArg₂ (fun x y : A => x + y) (hval n hn) (hval (fun i => -n i) hnneg)
  have hnslash : cliffordSlash γ (fun i => -n i) = -cliffordSlash γ n := by
    simp [cliffordSlash]
  simp only [Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib,
    add_neg_cancel, hnslash] at hadd
  have hzero : ((2 * a * m : ℝ) : ℂ) • (1 : A) = 0 := by
    calc
      _ = (Complex.I • cliffordSlash γ n + ((a * m : ℝ) : ℂ) • (1 : A)) +
          (Complex.I • (-cliffordSlash γ n) + ((a * m : ℝ) : ℂ) • (1 : A)) := by
            push_cast
            module
      _ = 0 := hadd.symm
  have hh := congrArg norm hzero
  rw [norm_smul, norm_one, mul_one, norm_zero, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * a * m)] at hh
  nlinarith [mul_pos ha hm]

theorem stableHalf_ward_origin_norm_limit [DecidableEq ι]
    [StarRing A] [StarModule ℂ A] [CStarRing A] [NormOneClass A]
    (γ : ι → A) (hγ : ∀ i, star (γ i) = γ i)
    (hClifford : ∀ i j, γ i * γ j + γ j * γ i =
      if i = j then (2 : ℂ) • (1 : A) else 0)
    (a m : ℝ) (Γ : ι → (ι → ℝ) → (ι → ℝ) → A)
    (hward : ∀ p' p, (∑ i, ((p' i - p i : ℝ) : ℂ) • Γ i p' p) =
      cliffordInverseSymbol γ (kernel a 0) m p' - cliffordInverseSymbol γ (kernel a 0) m p)
    (n : ι → ℝ) (hn : ∑ i, n i ^ 2 = 1) :
    Tendsto (fun R : ℝ => ‖∑ i, (n i : ℂ) • Γ i (fun j => R * n j) 0‖ ^ 2)
      (𝓝[>] 0) (𝓝 (1 + a ^ 2 * m ^ 2)) := by
  have hG := clifford_unit_contraction γ hγ hClifford n hn
  have he := wardRadialSymbol_norm_sq (cliffordSlash γ n) hG.1 hG.2 1 (a * m)
  have he' : ‖Complex.I • cliffordSlash γ n + ((a * m : ℝ) : ℂ) • (1 : A)‖ ^ 2 =
      1 + a ^ 2 * m ^ 2 := by
    simpa only [wardRadialSymbol, Complex.ofReal_one, mul_one, one_pow, mul_pow] using he
  rw [← he']
  exact (stableHalf_ward_origin_limit γ a m Γ hward n hn).norm.pow 2

end UV
