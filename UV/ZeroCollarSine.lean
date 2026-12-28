import UV.ZeroCollarForm

/-! Normalized elementary Dirichlet waves on a regular cell. Compute the exact kinetic cost and prove orthogonality directly from the two weak equations. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {a b : ℝ}

def waveNumber (a b : ℝ) (k : ℕ) := ((k:ℝ)+1)*π/(b-a)

def scale (a b : ℝ) := √(2/(b-a))

def sine (a b : ℝ) (k : ℕ) (r : ℝ) :=
  scale a b*sin (waveNumber a b k*(r-a))

def cosine (a b : ℝ) (k : ℕ) (r : ℝ) :=
  scale a b*cos (waveNumber a b k*(r-a))*waveNumber a b k

theorem sine_deriv (a b : ℝ) (k : ℕ) (r : ℝ) :
    HasDerivAt (sine a b k) (cosine a b k r) r := by
  have h := ((((hasDerivAt_id' r).sub_const a).const_mul (waveNumber a b k)).sin).const_mul
    (scale a b)
  simpa only [sine,cosine,mul_one,mul_assoc] using h

theorem cosine_deriv (a b : ℝ) (k : ℕ) (r : ℝ) :
    HasDerivAt (cosine a b k) (-(waveNumber a b k)^2*sine a b k r) r := by
  have h := (((((hasDerivAt_id' r).sub_const a).const_mul (waveNumber a b k)).cos).const_mul
    (scale a b)).mul_const (waveNumber a b k)
  convert h using 1
  unfold sine
  ring

theorem sine_cont (a b : ℝ) (k : ℕ) : Continuous (sine a b k) := by unfold sine;fun_prop

theorem cosine_cont (a b : ℝ) (k : ℕ) : Continuous (cosine a b k) := by unfold cosine;fun_prop

theorem sine_left (a b : ℝ) (k : ℕ) : sine a b k a=0 := by simp [sine]

theorem sine_right (h : a<b) (k : ℕ) : sine a b k b=0 := by
  rw [sine,waveNumber,div_mul_cancel₀ _ (sub_pos.mpr h).ne']
  have he := Real.sin_nat_mul_pi (k+1)
  push_cast at he
  rw [he,mul_zero]

theorem sine_weak (h : a<b) (j k : ℕ) :
    (∫ r in a..b,cosine a b j r*cosine a b k r)=
      (waveNumber a b j)^2*(∫ r in a..b,sine a b j r*sine a b k r) := by
  have hc := ((cosine_cont a b j).mul (cosine_cont a b k)).intervalIntegrable a b (μ:=volume)
  have hs := ((sine_cont a b j).mul (sine_cont a b k)).intervalIntegrable a b (μ:=volume)
  let W := fun r => cosine a b j r*cosine a b k r-
    (waveNumber a b j)^2*(sine a b j r*sine a b k r)
  have hd (r : ℝ) : HasDerivAt (fun t => cosine a b j t*sine a b k t) (W r) r := by
    convert (cosine_deriv a b j r).mul (sine_deriv a b k r) using 1
    unfold W
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hc.sub (hs.const_mul _))
  unfold W at he
  rw [intervalIntegral.integral_sub hc (hs.const_mul _),intervalIntegral.integral_const_mul,
    sine_right h,sine_left,mul_zero,mul_zero,sub_zero] at he
  exact sub_eq_zero.mp he

theorem sine_norm (h : a<b) (k : ℕ) :
    (∫ r in a..b,sine a b k r^2)=1 ∧
    (∫ r in a..b,cosine a b k r^2)=waveNumber a b k^2 := by
  let w := waveNumber a b k
  have hp := sub_pos.mpr h
  have hw : 0<w := by unfold w waveNumber;positivity
  have he : (∫ r in a..b,cosine a b k r^2)=w^2*(∫ r in a..b,sine a b k r^2) := by
    simpa only [sq,w] using sine_weak h k k
  have hi (r : ℝ) : cosine a b k r^2+w^2*sine a b k r^2=w^2*(2/(b-a)) := by
    unfold cosine sine
    rw [←show scale a b^2=2/(b-a) from Real.sq_sqrt (by positivity)]
    unfold w
    linear_combination (scale a b^2*waveNumber a b k^2)*
      Real.sin_sq_add_cos_sq (waveNumber a b k*(r-a))
  have hc := congrArg (fun (F : ℝ → ℝ) => ∫ r in a..b,F r) (funext hi)
  dsimp only at hc
  rw [intervalIntegral.integral_add (((cosine_cont a b k).pow 2).intervalIntegrable _ _)
      ((((sine_cont a b k).pow 2).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,he] at hc
  rw [show (b-a)*(w^2*(2/(b-a)))=2*w^2 by field_simp] at hc
  have hn : (∫ r in a..b,sine a b k r^2)=1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hw.ne')
    linarith
  exact ⟨hn,by rw [he,hn,mul_one]⟩

theorem sine_orthogonal (h : a<b) {j k : ℕ} (hk : j≠k) :
    (∫ r in a..b,sine a b j r*sine a b k r)=0 := by
  have he := sine_weak h k j
  simp_rw [mul_comm (cosine a b k _) (cosine a b j _),
    mul_comm (sine a b k _) (sine a b j _)] at he
  rw [sine_weak h] at he
  have hm : StrictMono (fun i => waveNumber a b i^2) := by
    intro i l hil
    have hp := sub_pos.mpr h
    change waveNumber a b i^2<waveNumber a b l^2
    unfold waveNumber
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (show (i:ℝ)+1<(l:ℝ)+1 by gcongr) pi_pos) hp) (by positivity) (by decide : (2:ℕ)≠0)
  exact (mul_eq_mul_right_iff.mp he).resolve_left (hm.injective.ne hk)

end UV.QuarticTrace