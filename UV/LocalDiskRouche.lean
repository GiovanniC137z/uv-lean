import UV.DiskHomotopy
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Local scalar Rouche stability for the actual finite analytic zero
divisor.  It is proved from the constructed disk argument principle and
its homotopy continuity, and will be used only on small disks contained
in a general compact analytic domain. -/

noncomputable section
open Set Metric Filter Complex
open scoped Topology

namespace UV

theorem disk_scalar_rouche_count
    {f g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r))
    (hg : AnalyticOnNhd ℂ g (closedBall c r))
    (hsmall : ∀ z ∈ sphere c r, ‖g z - f z‖ < ‖f z‖) :
    diskZeroCount g c r = diskZeroCount f c r := by
  let F : ℝ → ℂ → ℂ := fun t z => f z + (t : ℂ) * (g z - f z)
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (F t) (closedBall c r) := by
    intro t _
    exact hf.add (analyticOnNhd_const.mul (hg.sub hf))
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere c r, F t z ≠ 0 := by
    intro t ht z hz heq
    have htNorm : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact ht.2
    have hlt : ‖(t : ℂ) * (g z - f z)‖ < ‖f z‖ :=
      (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) htNorm).trans_lt (hsmall z hz))
    have he : f z = -((t : ℂ) * (g z - f z)) := eq_neg_of_add_eq_zero_left heq
    have hn := congrArg norm he
    rw [norm_neg] at hn
    exact (ne_of_lt hlt) hn.symm
  have hc : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ sphere c r) := by
    exact (hf.continuousOn.comp continuous_snd.continuousOn (fun p hp => sphere_subset_closedBall hp.2)).add
      ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        ((hg.continuousOn.comp continuous_snd.continuousOn (fun p hp => sphere_subset_closedBall hp.2)).sub
          (hf.continuousOn.comp continuous_snd.continuousOn (fun p hp => sphere_subset_closedBall hp.2))))
  have hdformula (t : ℝ) (z : ℂ) (hz : z ∈ closedBall c r) :
      deriv (F t) z = deriv f z + (t : ℂ) * (deriv g z - deriv f z) := by
    exact ((hf z hz).differentiableAt.hasDerivAt.add
      (((hg z hz).differentiableAt.hasDerivAt.sub (hf z hz).differentiableAt.hasDerivAt).const_mul
        (t : ℂ))).deriv
  have hd : ContinuousOn (fun p : ℝ × ℂ => deriv (F p.1) p.2)
      (Icc (0 : ℝ) 1 ×ˢ sphere c r) := by
    have hdc : ContinuousOn (fun p : ℝ × ℂ => deriv f p.2 + (p.1 : ℂ) *
        (deriv g p.2 - deriv f p.2)) (Icc (0 : ℝ) 1 ×ˢ sphere c r) := by
      exact (hf.deriv.continuousOn.comp continuous_snd.continuousOn (fun p hp => sphere_subset_closedBall hp.2)).add
        ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
          ((hg.deriv.continuousOn.comp continuous_snd.continuousOn (fun p hp => sphere_subset_closedBall hp.2)).sub
            (hf.deriv.continuousOn.comp continuous_snd.continuousOn (fun p hp => sphere_subset_closedBall hp.2))))
    exact hdc.congr (fun p hp => hdformula p.1 p.2 (sphere_subset_closedBall hp.2))
  have h := disk_zeroCount_homotopy hr hA hb hc hd 1 (by norm_num)
  simpa only [F, Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero,
    zero_mul, add_zero] using h

end UV
