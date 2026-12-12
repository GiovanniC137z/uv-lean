import UV.CTRootedVacuum
import Mathlib.Tactic

/-! Positive real-axis matrix transports. All products are kept
ordered, including the two generally noncommuting survival matrices
at three exits. The scalar law may be continuous, atomic or mixed. -/
noncomputable section
namespace UV.MeasuredFinish
open Matrix MeasureTheory Real

def stopPhi (μ : Measure ℝ) (z : ℝ) := (∫ t, log (1+t/z) ∂μ)/2
def pLog (μ : Measure ℝ) (m z : ℝ) := (∫ t, log ((z+t)/m^2) ∂μ)/2

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m z : ℝ}

theorem stopping_integral (hμ : ∀ᵐ t ∂μ, 0<t) (hm : 0<m) (hz : 0<z)
    (hi : Integrable (fun t => log (t/m^2)) μ) :
    Integrable (fun t => log (1+t/z)) μ ∧
      pLog μ m z = stopPhi μ z + log z/2-log m := by
  have hp : Integrable (fun t => log (1+t/z)) μ := by
    apply ((integrable_const (log (1+m^2/z))).add hi.abs).mono' (show AEStronglyMeasurable (fun t => log (1+t/z)) μ from (measurable_log.comp (by fun_prop : Measurable (fun t => 1+t/z))).aestronglyMeasurable)
    filter_upwards [hμ] with t ht
    simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg (show 1≤1+t/z by
      exact le_add_of_nonneg_right (by positivity))),Pi.add_apply]
    by_cases h : t≤m^2
    · exact (log_le_log (by positivity) (add_le_add_left
        (div_le_div_of_nonneg_right h hz.le) 1)).trans (le_add_of_nonneg_right (abs_nonneg _))
    · refine le_trans ?_ (add_le_add_left (le_abs_self _) _)
      rw [←log_mul (by positivity) (by positivity)]
      apply log_le_log (by positivity)
      field_simp; nlinarith [mul_pos hz (sub_pos.mpr (lt_of_not_ge h))]
  refine ⟨hp,?_⟩
  have eq : (fun t => log ((z+t)/m^2)) =ᵐ[μ]
      (fun t => log (1+t/z)+log z-2*log m) := by
    filter_upwards [hμ] with t ht
    rw [log_div (by positivity) (by positivity),log_pow,
      ←log_mul (by positivity) hz.ne',show (1+t/z)*z=z+t by field_simp]
    norm_num
  unfold pLog stopPhi
  rw [integral_congr_ae eq,
    integral_sub ((show Integrable (fun t => log (1+t/z)+log z) μ from hp.add (integrable_const _))) (integrable_const _),
    integral_add hp (integrable_const _)]
  simp [Measure.real]
  ring

theorem stopping_cancellation (hμ : ∀ᵐ t ∂μ, 0<t) (hm : 0<m) (hz : 0<z)
    (hi : Integrable (fun t => log (t/m^2)) μ) :
    m / √z * exp (-stopPhi μ z) = exp (-pLog μ m z) := by
  rw [(stopping_integral hμ hm hz hi).2,
    show -(stopPhi μ z+log z/2-log m) = (log m-log (√z)) + -stopPhi μ z by
      rw [log_sqrt hz.le]; ring,
    exp_add,exp_sub,exp_log hm,exp_log (sqrt_pos.mpr hz)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

def liftSlot (U : Matrix.unitaryGroup ι ℂ) (f : ι→ℝ) : M :=
  U.val * diagonal (fun i => (f i:ℂ)) * star U.val

private theorem lift_mul (U : Matrix.unitaryGroup ι ℂ) (f g : ι→ℝ) :
    liftSlot U f * liftSlot U g = liftSlot U (fun i => f i*g i) := by
  have hu : star U.val * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  unfold liftSlot
  rw [← mul_assoc,← mul_assoc, mul_assoc (U.val * diagonal _),hu,mul_one,
    mul_assoc U.val,diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

private theorem lift_one (U : Matrix.unitaryGroup ι ℂ) :
    liftSlot U (fun _ => 1) = 1 := by
  simp [liftSlot]

private theorem lift_star (U : Matrix.unitaryGroup ι ℂ) (f : ι→ℝ) :
    (liftSlot U f)ᴴ = liftSlot U f := by
  have e : star (fun i => (f i:ℂ)) = (fun i => (f i:ℂ)) := by ext; simp
  simp [liftSlot,star_eq_conjTranspose,e,Matrix.mul_assoc]

private theorem lift_inverse (U : Matrix.unitaryGroup ι ℂ) (f : ι→ℝ) :
    (liftSlot U (fun i => exp (f i)))⁻¹=liftSlot U (fun i => exp (-f i)) := by
  apply Matrix.inv_eq_right_inv
  rw [lift_mul,←lift_one U]
  congr 1
  funext i
  rw [←exp_add,add_neg_cancel,exp_zero]

/-- H=G² is evaluated on the actual orthonormal eigenbasis of G.
The polar reciprocal, exit factor, P and its inverse square root
all use the same squared eigenvalues. -/
theorem join_congruence (hμ : ∀ᵐ t ∂μ, 0<t) (hm : 0<m)
    (hi : Integrable (fun t => log (t/m^2)) μ) (γ K : M)
    (h : (γ*K).IsHermitian) (gap : ∀ i, h.eigenvalues i ≠ 0) :
    let U := h.eigenvectorUnitary
    let H := fun i => (h.eigenvalues i)^2
    let D := K * liftSlot U (fun i => m/√(H i)) *
      liftSlot U (fun i => exp (-stopPhi μ (H i)))
    let P := liftSlot U (fun i => exp (pLog μ m (H i)))
    let S := liftSlot U (fun i => exp (-pLog μ m (H i)/2))
    (γ*K)^2=liftSlot U H ∧ D=K*P⁻¹ ∧ S*S=P⁻¹ ∧ γ*D=S*(γ*K)*S := by
  intro U H D P S
  have eg : γ*K = liftSlot U h.eigenvalues := h.spectral_theorem
  have ed : D = K * P⁻¹ := by
    unfold D P
    rw [lift_inverse,mul_assoc,lift_mul]
    congr 2
    funext i
    exact stopping_cancellation hμ hm (sq_pos_of_ne_zero (gap i)) hi
  have es : S*S=P⁻¹ := by
    unfold S P
    rw [lift_mul,lift_inverse]
    congr 1
    funext i
    rw [←exp_add]
    congr 1; ring
  refine ⟨?_,ed,es,?_⟩
  · rw [sq,eg,lift_mul]; simp only [H,sq]
  · rw [ed,←mul_assoc,eg,←es]
    unfold S
    rw [lift_mul,lift_mul,lift_mul,lift_mul]
    congr 1; funext i; ring

def step {A : M} (h : A.IsHermitian) (x : ℝ) : M :=
  liftSlot h.eigenvectorUnitary (fun i => exp (x*h.eigenvalues i))

theorem step_add {A : M} (h : A.IsHermitian) (x y : ℝ) :
    step h x * step h y = step h (x+y) := by
  unfold step
  rw [lift_mul]
  congr 1; funext i; rw [add_mul,exp_add]

theorem step_star {A : M} (h : A.IsHermitian) (x : ℝ) : (step h x)ᴴ=step h x :=
  lift_star _ _

theorem step_inverse {A : M} (h : A.IsHermitian) (x : ℝ) : (step h x)⁻¹=step h (-x) := by
  unfold step
  rw [lift_inverse]
  simp only [neg_mul]

/-- The first scalar segment contributes (z/(z+a))^(1/4) to A.
The next two segments multiply it on the left, first P, then Q.
No reordering of Q with P is necessary. -/
theorem three_exits {P Q : M} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    {a b c : ℝ} (hz : 0<z) (ha : 0<a) :
    let t := √(√(z/(z+a)))
    let x := log ((z+b)/(z+a))/4
    let y := log ((z+c)/(z+b))/4
    let A := (t:ℂ) • (step hQ (-y) * step hP (-x))
    let D := step hP x
    ((√z:ℝ):ℂ)⁻¹ • (Aᴴ*A)⁻¹ =
      ((√(z+a)/z:ℝ):ℂ) • (D*step hQ (log ((z+c)/(z+b))/2)*D) := by
  intro t x y A D
  have ht : t*t=√z/√(z+a) := by
    unfold t
    rw [←sq,sq_sqrt (by positivity),sqrt_div hz.le]
  have hs : ((√z:ℝ):ℂ)⁻¹ * (t:ℂ)⁻¹ * (t:ℂ)⁻¹ = ((√(z+a)/z:ℝ):ℂ) := by
    rw [mul_assoc,←mul_inv,←Complex.ofReal_mul,ht]
    push_cast
    have he : ((√z:ℝ):ℂ)^2=z := by exact_mod_cast sq_sqrt hz.le
    have hn : ((√z:ℝ):ℂ)≠0 := by exact_mod_cast (sqrt_pos.mpr hz).ne'
    have hn' : ((√(z+a):ℝ):ℂ)≠0 := by exact_mod_cast (sqrt_pos.mpr (by positivity : 0<z+a)).ne'
    field_simp; rw [he]; simp [hz.ne']
  letI : Invertible (t:ℂ) := invertibleOfNonzero (by exact_mod_cast (show 0<t by unfold t; positivity).ne')
  unfold A D
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_mul,
    step_star,step_star,Matrix.mul_inv_rev,Matrix.inv_smul,Matrix.inv_smul,
    Matrix.mul_inv_rev,Matrix.mul_inv_rev,step_inverse,step_inverse,neg_neg,neg_neg,
    smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,invOf_eq_inv,←mul_assoc,hs]
  rw [mul_assoc (step hP x) (step hQ y) (step hQ y),step_add,show y+y=log ((z+c)/(z+b))/2 by unfold y; ring]
  all_goals
    rw [det_mul]
    apply IsUnit.mul <;> rw [←Matrix.isUnit_iff_isUnit_det]
    all_goals
      first | apply Matrix.isUnit_of_right_inverse (B:=step hP x); rw [step_add] | apply Matrix.isUnit_of_right_inverse (B:=step hQ y); rw [step_add]
      rw [neg_add_cancel]
      simp only [step,zero_mul,exp_zero,lift_one]

end UV.MeasuredFinish
