import Mathlib.Analysis.Calculus.Taylor

/-! A quantitative odd Taylor remainder obtained from an actual C3
function and its third Fréchet derivative bound on a ball. -/
noncomputable section
open Set Metric Filter
open scoped Topology BigOperators

namespace UV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iteratedDeriv_on_ray {G : E → ℝ} (hG : ContDiff ℝ 3 G)
    (Q : E) (s : ℝ) {n : ℕ} (hn : n ≤ 3) :
    iteratedDeriv n (fun y : ℝ => G (y • Q)) s =
      iteratedFDeriv ℝ n G (s • Q) (fun _ => Q) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ Q
  change iteratedDeriv n (G ∘ L) s = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hG s (by exact_mod_cast hn)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    L, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

theorem norm_ray_quadratic_taylor_remainder {G : E → ℝ} (hG : ContDiff ℝ 3 G)
    {r B : ℝ} (hB : ∀ x ∈ closedBall (0 : E) r, ‖iteratedFDeriv ℝ 3 G x‖ ≤ B)
    {Q : E} (hQ : ‖Q‖ ≤ r) :
    ‖G Q - (G 0 + fderiv ℝ G 0 Q +
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 G 0 (fun _ => Q))‖ ≤ B * ‖Q‖ ^ 3 / 2 := by
  let g : ℝ → ℝ := fun y => G (y • Q)
  have hg : ContDiff ℝ 3 g := by
    exact hG.comp (ContinuousLinearMap.toSpanSingleton ℝ Q).contDiff
  have hwithin (n : ℕ) (hn : n ≤ 3) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin n g (Icc 0 1) s = iteratedDeriv n g s :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      ((hg.of_le (by exact_mod_cast hn)).contDiffAt) hs
  have hthird (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin 3 g (Icc 0 1) s‖ ≤ B * ‖Q‖ ^ 3 := by
    rw [hwithin 3 le_rfl s hs, iteratedDeriv_on_ray hG Q s le_rfl]
    have hsQ : s • Q ∈ closedBall (0 : E) r := by
      simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg Q) hs.2).trans hQ
    calc
      _ ≤ ‖iteratedFDeriv ℝ 3 G (s • Q)‖ * ∏ _ : Fin 3, ‖Q‖ :=
        (iteratedFDeriv ℝ 3 G (s • Q)).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 3 G (s • Q)‖ * ‖Q‖ ^ 3 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hB _ hsQ) (by positivity)
  have ht := taylor_mean_remainder_bound (n := 2) (f := g)
    (a := 0) (b := 1) (x := 1) (by norm_num) hg.contDiffOn (by constructor <;> norm_num) hthird
  have hfirst : iteratedDerivWithin 1 g (Icc 0 1) 0 = fderiv ℝ G 0 Q := by
    rw [hwithin 1 (by norm_num) 0 (by constructor <;> norm_num), iteratedDeriv_on_ray hG Q 0 (by norm_num)]
    simp only [zero_smul, iteratedFDeriv_one_apply]
  have hsecond : iteratedDerivWithin 2 g (Icc 0 1) 0 =
      iteratedFDeriv ℝ 2 G 0 (fun _ => Q) := by
    rw [hwithin 2 (by norm_num) 0 (by constructor <;> norm_num), iteratedDeriv_on_ray hG Q 0 (by norm_num)]
    simp only [zero_smul]
  norm_num [taylorWithinEval_succ, hfirst, hsecond, g, Nat.factorial] at ht
  simpa only [Real.norm_eq_abs] using ht

theorem norm_cubic_odd_taylor_remainder {G : E → ℝ} (hG : ContDiff ℝ 3 G)
    {r B : ℝ} (hB : ∀ x ∈ closedBall (0 : E) r, ‖iteratedFDeriv ℝ 3 G x‖ ≤ B)
    {Q : E} (hQ : ‖Q‖ ≤ r) :
    ‖G Q - G (-Q) - 2 * fderiv ℝ G 0 Q‖ ≤ B * ‖Q‖ ^ 3 := by
  have hp := norm_ray_quadratic_taylor_remainder hG hB hQ
  have hn := norm_ray_quadratic_taylor_remainder hG hB (Q := -Q) (by simpa only [norm_neg] using hQ)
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
