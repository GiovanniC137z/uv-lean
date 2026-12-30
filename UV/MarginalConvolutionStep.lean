import UV.MarginalConvolutionScale

/-! A two-sided estimate for one convolution step. No large-shift
restriction is imposed, so the estimates iterate on the whole line. -/
noncomputable section
open MeasureTheory Real Set
namespace UV.Marginal

def U (n : ℕ) (s x : ℝ) :=
  cost n * L s^n * (K (size s) x + K (size s) (s-x))
def step (n : ℕ) (s x : ℝ) := f x * profile n (s-x)

theorem step_pos (n : ℕ) (s x : ℝ) : 0 < step n s x :=
  mul_pos (one_div_pos.mpr (size_pos x)) (profile_pos _ _)

theorem step_meas (n : ℕ) (s : ℝ) : Measurable (step n s) := by
  unfold step f profile L size
  fun_prop

theorem step_upper (n : ℕ) (s x : ℝ) : step n s x ≤ U n s x := by
  have h := size_pos s
  have he : 0 ≤ cost n * L s^n := mul_nonneg (cost_pos _).le (pow_nonneg (log_pos _).le _)
  unfold step f profile U
  rw [div_mul_div_comm,one_mul]
  rcases le_total |x| |s-x| with b|b
  · exact (scale_bound (show s=x+(s-x) by ring) b le_rfl n).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (K_nonneg h _)) he)
  rw [mul_comm (size x)]
  exact (scale_bound (show s=s-x+x by ring) b b n).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (K_nonneg h _)) he)

theorem step_lower {s x : ℝ} (hx : x ∈ Ioc 0 (size s/2)) (n : ℕ) :
    (L s/2)^n/(2*size s) * (1/(1+x)) ≤ step n s x := by
  have h1 := size_pos s
  have h2 := size_pos (s-x)
  have h0 := hx.1
  have h3 := hx.2
  have h4 : size (s-x) ≤ 2*size s := by
    have u := abs_sub s x
    rw [abs_of_pos h0] at u
    unfold size at *
    linarith
  have h5 : L s/2 ≤ L (s-x) := by
    have b : 2+|s| ≤ 2*(2+|s-x|) := by
      have p := abs_add_le (s-x) x
      rw [sub_add_cancel,abs_of_pos h0] at p
      unfold size at h3
      linarith
    have e := log_le_log (by positivity : 0 < 2+|s|) b
    rw [log_mul (by norm_num) (by positivity)] at e
    unfold L
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (le_add_of_nonneg_right (abs_nonneg (s-x)))]
  rw [step,mul_comm (f x),show f x = 1/(1+x) by rw [f,size,abs_of_pos h0]]
  exact mul_le_mul_of_nonneg_right (div_le_div₀ (pow_nonneg (log_pos _).le _)
    (pow_le_pow_left₀ (half_pos (log_pos s)).le h5 _) h2 h4) (by positivity)

theorem integral_step_upper (n : ℕ) (s : ℝ) :
    Integrable (step n s) ∧ ∫ x, step n s x ≤ 20*cost n*profile (n+1) s := by
  have h := size_pos s
  obtain ⟨i,j⟩ := K_integrable h s
  have hi : Integrable (U n s) := (i.add j).const_mul _
  have hs : Integrable (step n s) := by
    refine hi.mono' (step_meas n s).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_of_nonneg (step_pos _ _ _).le]
    exact step_upper n s x
  refine ⟨hs,(integral_mono hs hi (step_upper n s)).trans ?_⟩
  unfold U
  rw [integral_const_mul,integral_add i j,K_mass h,K_shift_mass h,
    show log (1+size s) = L s by unfold L size; ring_nf,profile,pow_succ]
  have t := log_pos s
  have e := cost_pos n
  field_simp
  nlinarith [log_ge s]

theorem integral_step_lower (n : ℕ) (s : ℝ) :
    (4*2^n)⁻¹ * profile (n+1) s ≤ ∫ x, step n s x := by
  have h := size_pos s
  have i := (integral_step_upper n s).1
  have l : L s/2 ≤ log (1+size s/2) := by
    have e : 2+|s| ≤ (1+size s/2)^2 := by unfold size; nlinarith [abs_nonneg s,sq_nonneg |s|]
    have g := log_le_log (by positivity : 0 < 2+|s|) e
    rw [log_pow] at g
    norm_num at g
    unfold L
    linarith
  have a := harmonic (half_pos h)
  have b := (a.1.const_mul ((L s/2)^n/(2*size s)))
  refine le_trans ?_ (setIntegral_le_integral (s:=Ioc 0 (size s/2)) i
    (.of_forall fun x => (step_pos _ _ _).le))
  refine le_trans ?_ (integral_mono_ae b i.integrableOn
    ((ae_restrict_mem measurableSet_Ioc).mono (fun _ hx => step_lower hx n)))
  rw [integral_const_mul,a.2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l
    (by have := log_pos s; positivity : 0 ≤ (L s/2)^n/(2*size s)))
  rw [profile,pow_succ,div_pow]
  apply le_of_eq
  field_simp
  ring

end UV.Marginal
