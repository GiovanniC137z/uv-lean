import UV.EditionHardPhoton

/-! A marked end is a curl on the spatial and axial coordinates of
the fixed plane. Contract one or two marked ends with a transverse
projector of norm at most one. -/
noncomputable section
namespace UV.EditionHard
open UV.SectorPlane MeasureTheory Real
local notation "E" => OSFourSpace
variable (T : E →ₗᵢ[ℝ] WilsonBallSpace (Fin 248)) (L μ : ℝ)

def markWeight (b : ℕ) (p : E) := ‖p‖^b * ‖readout T L p‖^b / (‖p‖^2+μ^2)
def grad (i j l : Fin 4) (p : E) : ℂ :=
  Complex.I * readout T L p * ((if j=l then (p i:ℂ) else 0) - (if i=l then (p j:ℂ) else 0))

theorem grad_bound (i j l : Fin 4) (p : E) :
    ‖grad T L i j l p‖ ≤ ‖p‖ * ‖readout T L p‖ := by
  have h (k : Fin 4) : ‖(p k : ℂ)‖ ≤ ‖p‖ := by
    rw [Complex.norm_real]
    exact PiLp.norm_apply_le p k
  rw [grad,norm_mul,norm_mul,Complex.norm_I,one_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases h₁ : j=l <;> by_cases h₂ : i=l
  · subst i; subst j; simp
  · simp only [if_pos h₁,if_neg h₂,sub_zero]; exact h i
  · simp only [if_neg h₁,if_pos h₂,zero_sub,norm_neg]; exact h j
  · simp [h₁,h₂]

theorem one_mark (p : E) (P : ℂ) (hp : ‖P‖ ≤ 1) (i j l : Fin 4) :
    ‖grad T L i j l p * P / ((‖p‖^2+μ^2:ℝ):ℂ)‖ ≤ markWeight T L μ 1 p := by
  rw [markWeight,pow_one,pow_one,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) hp).trans
    (grad_bound T L i j l p)) (by positivity)

theorem two_marks (p : E) (P : ℂ) (hp : ‖P‖ ≤ 1) (i j l r s k : Fin 4) :
    ‖grad T L i j l p * P * star (grad T L r s k p) / ((‖p‖^2+μ^2:ℝ):ℂ)‖ ≤
    markWeight T L μ 2 p := by
  rw [markWeight,norm_div,norm_mul,norm_star,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (by positivity),←mul_pow,sq (‖p‖ * ‖readout T L p‖)]
  exact div_le_div_of_nonneg_right (mul_le_mul
    ((mul_le_of_le_one_right (norm_nonneg _) hp).trans (grad_bound T L i j l p))
    (grad_bound T L r s k p) (norm_nonneg _) (by positivity)) (by positivity)

theorem logarithms (n : ℕ) {x : ℝ} (hx : 0≤x) :
    (1+log (1+x))^n ≤ (n.factorial:ℝ) * exp 1 * (1+x) := by
  have h := (div_le_iff₀ (by positivity : 0<(n.factorial:ℝ))).mp
    (pow_div_factorial_le_exp (1+log (1+x)) (by linarith [log_nonneg (show 1 ≤ 1+x by linarith)]) n)
  rw [exp_add,exp_log (by positivity)] at h
  exact h.trans_eq (by ring)

theorem weighted {b : ℕ} (hb : b=1 ∨ b=2) (hL : 0<L) (hm : 0<μ) (n : ℕ) :
    let g := fun p : E => (1+log (1+‖p‖))^n * markWeight T L μ b p
    Integrable g ∧ ∃ C : ℝ, ∀ p, |g p| ≤ C := by
  intro g
  have hc := readout_cont T L
  apply integrable_bounded
  · dsimp only [g,markWeight]; fun_prop
  · intro p
    have hn := log_nonneg (show 1 ≤ 1+‖p‖ by simp)
    dsimp only [g,markWeight]; positivity
  obtain ⟨B,hB,h⟩ := readout_bound T L hL
  let K := (n.factorial:ℝ)*exp 1
  have hk : 0<K := by unfold K; positivity
  refine ⟨K*B/μ^2,by positivity,fun p => ?_⟩
  have hr : ‖readout T L p‖ ≤ 1 := normal_shell_characteristic_le_one _
  have hc' : ‖readout T L p‖^b ≤ ‖readout T L p‖ := by
    rcases hb with rfl|rfl
    · simp
    · nlinarith [norm_nonneg (readout T L p)]
  have ht : ‖p‖^b ≤ (1+‖p‖)^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg p) (show ‖p‖≤1+‖p‖ by linarith) b).trans
    exact pow_le_pow_right₀ (by simp) (by omega)
  dsimp only [g,markWeight]
  apply (mul_le_mul (logarithms n (norm_nonneg p))
    (div_le_div₀ (by positivity) (mul_le_mul ht hc' (by positivity) (by positivity))
      (by positivity) (show μ^2 ≤ ‖p‖^2+μ^2 by nlinarith [sq_nonneg ‖p‖])) (by positivity)
       (by positivity)).trans
  rw [normalPhotonWeight,←div_eq_mul_inv]
  change K*(1+‖p‖)*_ ≤ _
  have h₁ : ‖readout T L p‖*(1+‖p‖)^11 ≤ B :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by decide : 11≤20))
      (norm_nonneg _)).trans (h p)
  field_simp
  rwa [mul_comm]

end UV.EditionHard
