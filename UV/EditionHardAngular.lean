import UV.ContinueHeatMaxwellSignSphere

/-! Fourth and mixed sixth moments on the unit sphere in four dimensions.
Use the same orthogonal coordinates as the heat-link calculation. -/
noncomputable section
namespace UV.EditionHard
open MeasureTheory Real Set UV.HeatMaxwell

private theorem heatGaussianLine_zero :
    (∫ t : ℝ, Real.exp (-(t ^ 2))) = Real.sqrt Real.pi := by
  have hh := integral_gaussian (1 : ℝ)
  simpa only [neg_one_mul, div_one] using hh

private theorem heatGaussianLine_two :
    (∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2))) = Real.sqrt Real.pi / 2 := by
  have hh := UV.centered_gaussian_half_recurrence 0
  norm_num at hh
  rw [UV.centered_gaussian_even_integral 1, hh, UV.gaussianEvenMoment_zero_zero]
  ring

private theorem heatGaussianFour (i j : ℕ) :
    (∫ x : UV.ScalarMomentum, (x 1) ^ i * (x 2) ^ j * Real.exp (-(‖x‖ ^ 2))) =
      Real.pi * (∫ t : ℝ, t ^ i * Real.exp (-(t ^ 2))) *
        (∫ t : ℝ, t ^ j * Real.exp (-(t ^ 2))) := by
  let f : Fin 4 → ℝ → ℝ := fun a t =>
    (if a = 1 then t ^ i else if a = 2 then t ^ j else 1) * Real.exp (-(t ^ 2))
  have hp := (PiLp.volume_preserving_ofLp (Fin 4)).integral_comp
    (EuclideanSpace.measurableEquiv (Fin 4)).measurableEmbedding
    (fun x : Fin 4 → ℝ => ∏ a, f a (x a))
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  have he : (fun x : UV.ScalarMomentum => ∏ a, f a (x a)) =
      fun x => (x 1) ^ i * (x 2) ^ j * Real.exp (-(‖x‖ ^ 2)) := by
    funext x
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
    simp only [Real.norm_eq_abs, sq_abs]
    simp [f, Fin.prod_univ_four, h02, h21, h31, h32]
    ring
  change (∫ x : UV.ScalarMomentum, ∏ a, f a (x a)) = ∫ x : Fin 4 → ℝ, ∏ a, f a (x a) at hp
  rw [← he, hp]
  change (∫ x : Fin 4 → ℝ, ∏ a, f a (x a) ∂Measure.pi (fun _ => volume)) = _
  rw [integral_fintype_prod_eq_prod f, Fin.prod_univ_four]
  simp [f, h02, h21, h31, h32, heatGaussianLine_zero]
  have hpi : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
  calc
    _ = (Real.sqrt Real.pi) ^ 2 * (∫ t : ℝ, t ^ i * Real.exp (-(t ^ 2))) *
      (∫ t : ℝ, t ^ j * Real.exp (-(t ^ 2))) := by ring
    _ = _ := by rw [hpi]

private theorem heatGaussianRadial (n : ℕ) :
    (∫ r in Ioi (0 : ℝ), r ^ (2 * n + 1) * Real.exp (-(r ^ 2))) = (n.factorial : ℝ) / 2 := by
  have hs : (-1 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (2 * n + 1)]
  have he := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (2 * n + 1 : ℕ)) (b := 1)
    (by norm_num) hs (by norm_num)
  have harg : ((↑(2 * n + 1 : ℕ) : ℝ) + 1) / 2 = (n : ℝ) + 1 := by push_cast; ring
  rw [harg, Real.Gamma_nat_eq_factorial] at he
  rw [show (1 : ℝ) ^ (-((↑(2 * n + 1 : ℕ) : ℝ) + 1) / 2) = 1 from Real.one_rpow _,
    one_mul] at he
  simpa only [Real.rpow_two, Real.rpow_natCast, neg_one_mul, div_eq_mul_inv, one_mul,
    mul_comm ((2 : ℝ)⁻¹) _] using he

private theorem heatUnitSphere_mon_integrable (i j : ℕ) :
    Integrable (fun n : HeatUnitSphere => (n.1 1) ^ i * (n.1 2) ^ j)
      (volume : Measure UV.ScalarMomentum).toSphere := by
  have hc (a : Fin 4) : Continuous (fun n : HeatUnitSphere => n.1 a) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) a).comp continuous_subtype_val
  have h := ((hc 1).pow i).mul ((hc 2).pow j)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem fourth : (∫ t : ℝ, t ^ 4 * exp (-(t^2))) = 3*√π/4 := by
  have h := UV.centered_gaussian_half_recurrence 1
  have h' := UV.centered_gaussian_half_recurrence 0
  norm_num at h h'
  rw [UV.centered_gaussian_even_integral 2,h,h',UV.gaussianEvenMoment_zero_zero]
  ring

theorem sphere_four : heatSphereMoment 4 0 = π^2/4 := by
  have h := heat_weighted_polar 4 0 (fun r => Real.exp (-(r ^ 2)))
  have hc := heatGaussianFour 4 0
  simp only [pow_zero,mul_one,one_mul,heatGaussianLine_zero,fourth] at hc
  have hR := heatGaussianRadial 3
  norm_num at hR
  norm_num at h
  rw [hc,hR] at h
  nlinarith [congrArg (fun a => π*a) (Real.sq_sqrt Real.pi_nonneg)]

theorem sphere_mixed : heatSphereMoment 4 2 = π^2/32 := by
  have h := heat_weighted_polar 4 2 (fun r => Real.exp (-(r ^ 2)))
  have hc := heatGaussianFour 4 2
  rw [fourth,heatGaussianLine_two] at hc
  have hR := heatGaussianRadial 4
  norm_num at hR
  norm_num at h
  rw [hc,hR] at h
  nlinarith [congrArg (fun a => π*a) (Real.sq_sqrt Real.pi_nonneg)]

def second (d a b : ℝ) :=
  8*a^2*b/d^6 - 4*a^2/d^5 - 8*a*b/d^5 + 5*a/d^4 + 3*b/(2*d^4) - 5/(4*d^3)

def averaged (U x : ℝ) :=
  -(30*U^3+51*U^2*x+32*U*x^2+8*x^3)/(24*(U+x)^6)

set_option maxHeartbeats 650000 in
theorem mean {x U : ℝ} (hx : 0≤x) (hu : 0<U) :
    (∫ n : HeatUnitSphere, second (U+x) ((√x*n.1 1)^2) ((√x*n.1 2)^2)
      ∂(volume : Measure UV.ScalarMomentum).toSphere) = 2*π^2*averaged U x := by
  let g (i j : ℕ) (c : ℝ) (n : HeatUnitSphere) := c * ((n.1 1)^i * (n.1 2)^j)
  let d := U+x
  let A := 8*x^3/d^6
  let B := -4*x^2/d^5
  let C := -8*x^2/d^5
  let D := 5*x/d^4
  let G := 3*x/(2*d^4)
  let H := -5/(4*d^3)
  have h (n : HeatUnitSphere) :
      second (U+x) ((√x*n.1 1)^2) ((√x*n.1 2)^2) =
        g 4 2 A n + g 4 0 B n + g 2 2 C n + g 2 0 D n + g 0 2 G n + g 0 0 H n := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hx]
    dsimp [second,g,A,B,C,D,G,H,d]
    ring
  simp_rw [h]
  have hi (i j : ℕ) (c : ℝ) :
      Integrable (g i j c) (volume : Measure UV.ScalarMomentum).toSphere :=
    (heatUnitSphere_mon_integrable i j).const_mul c
  have h₁ := (hi 4 2 A).add (hi 4 0 B)
  have h₂ := h₁.add (hi 2 2 C)
  have h₃ := h₂.add (hi 2 0 D)
  have h₄ := h₃.add (hi 0 2 G)
  have h₅ := integral_add h₄ (hi 0 0 H)
  have i₄ := integral_add h₃ (hi 0 2 G)
  have i₃ := integral_add h₂ (hi 2 0 D)
  have i₂ := integral_add h₁ (hi 2 2 C)
  simp only [Pi.add_apply] at h₅ i₄ i₃ i₂
  rw [h₅,i₄,i₃,i₂,integral_add (hi 4 2 A) (hi 4 0 B)]
  have hg (i j : ℕ) (c : ℝ) :
      (∫ n : HeatUnitSphere, g i j c n ∂(volume : Measure UV.ScalarMomentum).toSphere) =
        c * heatSphereMoment i j := integral_const_mul _ _
  rw [hg,hg,hg,hg,hg,hg,sphere_mixed,sphere_four,heatSphereMoment_cross,heatSphereMoment_left,
    heatSphereMoment_right,heatSphereMoment_zero]
  dsimp [A,B,C,D,G,H,d,averaged]
  field_simp
  ring

end UV.EditionHard
