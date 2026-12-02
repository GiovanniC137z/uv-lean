import UV.StableDirectedBoundary
import UV.MasslessBranchExpansion
import Mathlib.Analysis.Meromorphic.Basic

/-! The stable-half massless coefficient has no meromorphic germ at the
branch point, even if agreement is requested only off the real axis. -/

noncomputable section
open Complex Filter Set Metric
open scoped Topology

namespace UV

theorem masslessStableCoefficient_rim (a : ℝ) {s η : ℝ}
    (hs : 0 < s) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => masslessStableCoefficient a
      ((s : ℂ) + Complex.I * (η * ε : ℝ))) (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * (η * a * Real.sqrt s : ℝ)) / (s : ℂ))) := by
  have ht : Tendsto (fun ε : ℝ => (s : ℂ) + Complex.I * (η * ε : ℝ))
      (𝓝[>] 0) (𝓝 (s : ℂ)) := by
    have hc : Continuous (fun ε : ℝ => (s : ℂ) + Complex.I * (η * ε : ℝ)) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (stable_half_coefficient_rim a hs.le hη).div ht
    (Complex.ofReal_ne_zero.mpr hs.ne')

theorem masslessStableCoefficient_no_continuous_crossing (a : ℝ) {s : ℝ}
    (hs : 0 < s) (hsin : Real.sin (a * Real.sqrt s) ≠ 0)
    {F : ℂ → ℂ} (hF : ContinuousAt F (s : ℂ))
    (hplus : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      F ((s : ℂ) + Complex.I * (ε : ℂ)) =
        masslessStableCoefficient a ((s : ℂ) + Complex.I * (ε : ℂ)))
    (hminus : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      F ((s : ℂ) - Complex.I * (ε : ℂ)) =
        masslessStableCoefficient a ((s : ℂ) - Complex.I * (ε : ℂ))) : False := by
  have hp : Tendsto (fun ε : ℝ => (s : ℂ) + Complex.I * (ε : ℂ))
      (𝓝[>] 0) (𝓝 (s : ℂ)) := by
    have hc : Continuous (fun ε : ℝ => (s : ℂ) + Complex.I * (ε : ℂ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun ε : ℝ => (s : ℂ) - Complex.I * (ε : ℂ))
      (𝓝[>] 0) (𝓝 (s : ℂ)) := by
    have hc : Continuous (fun ε : ℝ => (s : ℂ) - Complex.I * (ε : ℂ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hrp := masslessStableCoefficient_rim a hs (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hrm := masslessStableCoefficient_rim a hs (by norm_num : (-1 : ℝ) ^ 2 = 1)
  simp only [one_mul] at hrp
  simp only [neg_mul, one_mul, Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg] at hrm
  have heqp := tendsto_nhds_unique (hF.tendsto.comp hp)
    (hrp.congr' (hplus.mono fun _ h => h.symm))
  have heqm := tendsto_nhds_unique (hF.tendsto.comp hm)
    (hrm.congr' (hminus.mono fun _ h => h.symm))
  have he := heqp.symm.trans heqm
  have hsn : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hexp := congrArg (fun z : ℂ => z * (s : ℂ)) he
  simp only [div_mul_cancel₀ _ hsn] at hexp
  have hphasep := stable_half_coefficient_phase a s (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hphasem := stable_half_coefficient_phase a s (by norm_num : (-1 : ℝ) ^ 2 = 1)
  simp only [one_mul] at hphasep
  simp only [neg_mul, one_mul, Complex.ofReal_neg, mul_neg] at hphasem
  rw [hphasep, hphasem] at hexp
  have hi := congrArg Complex.im hexp
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.neg_im] at hi
  exact hsin (by linarith)

/-- No meromorphic germ can agree on the two sides of the selected slit
sheet. The value assigned on the cut itself plays no role in this result. -/
theorem masslessStableCoefficient_no_meromorphic_extension {a : ℝ} (ha : 0 < a) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      (∀ᶠ z : ℂ in 𝓝 0, z.im ≠ 0 → F z = masslessStableCoefficient a z) := by
  rintro ⟨F, hm, he⟩
  obtain ⟨rc, hrc, hc⟩ := Metric.mem_nhdsWithin_iff.mp hm.eventually_continuousAt
  obtain ⟨re, hre, he⟩ := Metric.mem_nhds_iff.mp he
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < s ∧ s < rc ∧ s < re ∧ a * Real.sqrt s < Real.pi := by
    have hlim : Tendsto (fun s : ℝ => a * Real.sqrt s) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => a * Real.sqrt s) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,
      (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).eventually
        (gt_mem_nhds hrc),
      (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).eventually
        (gt_mem_nhds hre), hlim.eventually (gt_mem_nhds Real.pi_pos)]
      with s hs hsc hse hsp
    exact ⟨hs, hsc, hse, hsp⟩
  obtain ⟨s, hs, hsc, hse, hsp⟩ := hsmall.exists
  have hF : ContinuousAt F (s : ℂ) := hc ⟨by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] using hsc,
    by simpa using Complex.ofReal_ne_zero.mpr hs.ne'⟩
  have hball : (s : ℂ) ∈ ball (0 : ℂ) re := by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] using hse
  have hside (η : ℝ) (hη : η ≠ 0) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      F ((s : ℂ) + Complex.I * (η * ε : ℝ)) =
        masslessStableCoefficient a ((s : ℂ) + Complex.I * (η * ε : ℝ)) := by
    have ht : Tendsto (fun ε : ℝ => (s : ℂ) + Complex.I * (η * ε : ℝ))
        (𝓝[>] 0) (𝓝 (s : ℂ)) := by
      have hc : Continuous (fun ε : ℝ => (s : ℂ) + Complex.I * (η * ε : ℝ)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (isOpen_ball.mem_nhds hball), self_mem_nhdsWithin]
      with ε hε hε0
    apply he hε
    simpa using mul_ne_zero hη (ne_of_gt (show 0 < ε from hε0))
  apply masslessStableCoefficient_no_continuous_crossing a hs
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha (Real.sqrt_pos.2 hs)) hsp).ne' hF
  · simpa using hside 1 one_ne_zero
  · simpa [sub_eq_add_neg] using hside (-1) (by norm_num)

theorem masslessStableCoefficient_not_meromorphicAt {a : ℝ} (ha : 0 < a) :
    ¬ MeromorphicAt (masslessStableCoefficient a) 0 := by
  intro h
  exact masslessStableCoefficient_no_meromorphic_extension ha
    ⟨masslessStableCoefficient a, h, Eventually.of_forall (fun _ _ => rfl)⟩

end UV
