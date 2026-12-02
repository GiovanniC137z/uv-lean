import UV.CubicOddTaylor

/-! A directional form of the odd cubic estimate. It is useful when
an explicit third derivative along a ray is simpler than its operator norm. -/
noncomputable section
open Set Metric
open scoped Topology BigOperators

namespace UV
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_ray_quadratic_taylor_remainder_of_deriv_bound
    {G : E → ℝ} (hG : ContDiff ℝ 3 G) (Q : E) {C : ℝ}
    (hC : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv 3 (fun y : ℝ => G (y • Q)) s‖ ≤ C) :
    ‖G Q - (G 0 + fderiv ℝ G 0 Q +
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 G 0 (fun _ => Q))‖ ≤ C / 2 := by
  let g : ℝ → ℝ := fun y => G (y • Q)
  have hg : ContDiff ℝ 3 g := hG.comp (ContinuousLinearMap.toSpanSingleton ℝ Q).contDiff
  have hwithin (n : ℕ) (hn : n ≤ 3) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin n g (Icc 0 1) s = iteratedDeriv n g s :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      ((hg.of_le (by exact_mod_cast hn)).contDiffAt) hs
  have ht := taylor_mean_remainder_bound (n := 2) (f := g)
    (a := 0) (b := 1) (x := 1) (by norm_num) hg.contDiffOn (by constructor <;> norm_num)
    (fun s hs => by rw [hwithin 3 le_rfl s hs]; exact hC s hs)
  have hfirst : iteratedDerivWithin 1 g (Icc 0 1) 0 = fderiv ℝ G 0 Q := by
    rw [hwithin 1 (by norm_num) 0 (by constructor <;> norm_num), iteratedDeriv_on_ray hG Q 0 (by norm_num)]
    simp only [zero_smul, iteratedFDeriv_one_apply]
  have hsecond : iteratedDerivWithin 2 g (Icc 0 1) 0 =
      iteratedFDeriv ℝ 2 G 0 (fun _ => Q) := by
    rw [hwithin 2 (by norm_num) 0 (by constructor <;> norm_num), iteratedDeriv_on_ray hG Q 0 (by norm_num)]
    simp only [zero_smul]
  norm_num [taylorWithinEval_succ, hfirst, hsecond, g, Nat.factorial] at ht
  simpa only [Real.norm_eq_abs] using ht

theorem norm_cubic_odd_taylor_remainder_of_ray_bound
    {G : E → ℝ} (hG : ContDiff ℝ 3 G) {r B : ℝ}
    (hB : ∀ P ∈ closedBall (0 : E) r, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv 3 (fun y : ℝ => G (y • P)) s‖ ≤ B * ‖P‖ ^ 3)
    {Q : E} (hQ : ‖Q‖ ≤ r) :
    ‖G Q - G (-Q) - 2 * fderiv ℝ G 0 Q‖ ≤ B * ‖Q‖ ^ 3 := by
  have hq : Q ∈ closedBall (0 : E) r := by simpa only [mem_closedBall, dist_zero_right] using hQ
  have hnq : -Q ∈ closedBall (0 : E) r := by
    simpa only [mem_closedBall, dist_zero_right, norm_neg] using hQ
  have hp := norm_ray_quadratic_taylor_remainder_of_deriv_bound hG Q (hB Q hq)
  have hn := norm_ray_quadratic_taylor_remainder_of_deriv_bound hG (-Q) (hB (-Q) hnq)
  have hH : iteratedFDeriv ℝ 2 G 0 (fun _ => -Q) =
      iteratedFDeriv ℝ 2 G 0 (fun _ => Q) := by
    have hh := (iteratedFDeriv ℝ 2 G 0).map_smul_univ (fun _ => (-1 : ℝ)) (fun _ => Q)
    simpa using hh
  rw [norm_neg, map_neg, hH] at hn
  have he : G Q - G (-Q) - 2 * fderiv ℝ G 0 Q =
      (G Q - (G 0 + fderiv ℝ G 0 Q +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 G 0 (fun _ => Q))) -
      (G (-Q) - (G 0 + -(fderiv ℝ G 0 Q) +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 G 0 (fun _ => Q))) := by ring
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)

end UV
