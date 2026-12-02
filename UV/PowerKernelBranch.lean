import UV.PowerKernelContinuation

/-! The nonintegral gamma-kernel exponent is a genuine branch point:
no meromorphic germ at the endpoint can agree with both sides of the
selected principal sheet. Combined with the integer pole calculation,
this covers every positive real exponent in the comparison table. -/

noncomputable section
open Complex Filter Set Metric
open scoped Topology

namespace UV

theorem principalInversePower_no_continuous_crossing {ν d : ℝ}
    (hν : ∀ n : ℤ, ν ≠ (n : ℝ)) (hd : 0 < d)
    {F : ℂ → ℂ} (hF : ContinuousAt F (-(d : ℂ)))
    (hplus : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      F (-(d : ℂ) + (ε : ℂ) * I) =
        principalInversePower ν (-(d : ℂ) + (ε : ℂ) * I))
    (hminus : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      F (-(d : ℂ) - (ε : ℂ) * I) =
        principalInversePower ν (-(d : ℂ) - (ε : ℂ) * I)) : False := by
  have hp : Tendsto (fun ε : ℝ => -(d : ℂ) + (ε : ℂ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(d : ℂ))) := by
    have h : Continuous (fun ε : ℝ => -(d : ℂ) + (ε : ℂ) * I) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun ε : ℝ => -(d : ℂ) - (ε : ℂ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(d : ℂ))) := by
    have h : Continuous (fun ε : ℝ => -(d : ℂ) - (ε : ℂ) * I) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have heqp := tendsto_nhds_unique (hF.tendsto.comp hp)
    ((principalInversePower_upper_rim ν hd).congr' (hplus.mono fun _ h => h.symm))
  have heqm := tendsto_nhds_unique (hF.tendsto.comp hm)
    ((principalInversePower_lower_rim ν hd).congr' (hminus.mono fun _ h => h.symm))
  exact principalInversePower_rims_ne hν d (heqp.symm.trans heqm)

/-- Agreement is requested only off the real axis. Thus no convention
for the function's point values on the cut can conceal the branch. -/
theorem principalInversePower_no_meromorphic_extension {ν : ℝ}
    (hν : ∀ n : ℤ, ν ≠ (n : ℝ)) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      (∀ᶠ z : ℂ in 𝓝 0, z.im ≠ 0 → F z = principalInversePower ν z) := by
  rintro ⟨F, hm, he⟩
  obtain ⟨rc, hrc, hc⟩ := Metric.mem_nhdsWithin_iff.mp hm.eventually_continuousAt
  obtain ⟨re, hre, he⟩ := Metric.mem_nhds_iff.mp he
  let d : ℝ := min rc re / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdrc : d < rc := by
    have hmin := min_le_left rc re
    dsimp [d]
    linarith
  have hdre : d < re := by
    have hmin := min_le_right rc re
    dsimp [d]
    linarith
  have hF : ContinuousAt F (-(d : ℂ)) := hc ⟨by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      using hdrc,
    by simpa using Complex.ofReal_ne_zero.mpr hd.ne'⟩
  have hball : -(d : ℂ) ∈ ball (0 : ℂ) re := by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      using hdre
  have hside (η : ℝ) (hη : η ≠ 0) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      F (-(d : ℂ) + (η * ε : ℝ) * I) =
        principalInversePower ν (-(d : ℂ) + (η * ε : ℝ) * I) := by
    have ht : Tendsto (fun ε : ℝ => -(d : ℂ) + (η * ε : ℝ) * I)
        (𝓝[>] (0 : ℝ)) (𝓝 (-(d : ℂ))) := by
      have h : Continuous (fun ε : ℝ => -(d : ℂ) + (η * ε : ℝ) * I) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (isOpen_ball.mem_nhds hball), self_mem_nhdsWithin]
      with ε hε hε0
    apply he hε
    simpa using mul_ne_zero hη (ne_of_gt (show 0 < ε from hε0))
  apply principalInversePower_no_continuous_crossing hν hd hF
  · simpa using hside 1 one_ne_zero
  · simpa [sub_eq_add_neg] using hside (-1) (by norm_num)

theorem powerKernel_no_meromorphic_extension {b ν : ℝ}
    (hb : 0 < b) (hν : ∀ n : ℤ, ν ≠ (n : ℝ)) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F (-(b : ℂ)) ∧
      (∀ᶠ z : ℂ in 𝓝 (-(b : ℂ)),
        z.im ≠ 0 → F z = powerKernelContinuation b ν z) := by
  rintro ⟨F, hm, he⟩
  let A : ℂ → ℂ := fun w => (b : ℂ) * (w - 1)
  have hA0 : A 0 = -(b : ℂ) := by dsimp [A]; ring
  have hA : AnalyticAt ℂ A 0 := by dsimp [A]; fun_prop
  have hm' : MeromorphicAt (F ∘ A) 0 :=
    (show MeromorphicAt F (A 0) by simpa only [hA0] using hm).comp_analyticAt hA
  apply principalInversePower_no_meromorphic_extension hν
  refine ⟨F ∘ A, hm', ?_⟩
  have ht : Tendsto A (𝓝 0) (𝓝 (-(b : ℂ))) := by
    simpa only [hA0] using hA.continuousAt.tendsto
  filter_upwards [ht.eventually he] with w hw
  intro hwi
  have hAi : (A w).im ≠ 0 := by
    simpa [A] using mul_ne_zero hb.ne' hwi
  have hc : 1 + A w / (b : ℂ) = w := by
    dsimp [A]
    field_simp [Complex.ofReal_ne_zero.mpr hb.ne']
    ring
  simpa only [Function.comp_def, powerKernelContinuation, hc] using hw hAi

theorem powerKernel_noninteger_not_meromorphic {b ν : ℝ}
    (hb : 0 < b) (hν : ∀ n : ℤ, ν ≠ (n : ℝ)) :
    ¬ MeromorphicAt (powerKernelContinuation b ν) (-(b : ℂ)) := by
  intro h
  exact powerKernel_no_meromorphic_extension hb hν
    ⟨powerKernelContinuation b ν, h, Eventually.of_forall (fun _ _ => rfl)⟩

theorem powerKernel_singularity_dichotomy {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν) :
    (∃ n : ℕ, 0 < n ∧ ν = (n : ℝ) ∧
      MeromorphicAt (powerKernelContinuation b ν) (-(b : ℂ)) ∧
      meromorphicOrderAt (powerKernelContinuation b ν) (-(b : ℂ)) = -(n : WithTop ℤ)) ∨
    (¬ ∃ F : ℂ → ℂ, MeromorphicAt F (-(b : ℂ)) ∧
      (∀ᶠ z : ℂ in 𝓝 (-(b : ℂ)),
        z.im ≠ 0 → F z = powerKernelContinuation b ν z)) := by
  classical
  by_cases hn : ∃ n : ℕ, ν = (n : ℝ)
  · obtain ⟨n, rfl⟩ := hn
    exact Or.inl ⟨n, by exact_mod_cast hν, rfl,
      powerKernel_integer_meromorphic b n (-(b : ℂ)), powerKernel_integer_pole_order hb n⟩
  · apply Or.inr
    apply powerKernel_no_meromorphic_extension hb
    intro n he
    have hn0 : 0 ≤ n := by exact_mod_cast (hν.le.trans_eq he)
    apply hn
    refine ⟨n.toNat, he.trans ?_⟩
    exact_mod_cast (Int.toNat_of_nonneg hn0).symm

end UV
