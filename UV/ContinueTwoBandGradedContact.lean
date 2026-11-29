import UV.ContinueTwoBandGradedResolvent

/-! Exact onsite interpolation and the finite-slot spatial contact. The term
proportional to the independent carrier frequency has identically zero slot
trace because the Wilson contact is odd for the same grading. -/

noncomputable section
open Matrix Complex
open scoped Matrix Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def GradedHopping.scale (A : GradedHopping ι) (r : ℝ) : GradedHopping ι where
  beta := A.beta
  hop := (r:ℂ) • A.hop
  betaHermitian := A.betaHermitian
  hopHermitian := by
    change ((r:ℂ) • A.hop)ᴴ = _
    rw [conjTranspose_smul,A.hopHermitian.eq]
    simp
  involution := A.involution
  odd := by rw [mul_smul_comm,smul_mul_assoc,A.odd,smul_neg]

theorem GradedHopping.interpolation_difference (A : GradedHopping ι) {m : ℝ} (hm : 0 < m) (ξ r s : ℝ) :
    (A.scale r).resolvent m ξ - (A.scale s).resolvent m ξ =
      ((s-r:ℝ):ℂ) • ((A.scale r).resolvent m ξ * A.hop * (A.scale s).resolvent m ξ) := by
  let U := fun v => (A.scale v).resolvent m ξ
  let P := fun v => (A.scale v).symbol m ξ
  have hP : P s - P r = ((s-r:ℝ):ℂ) • A.hop := by
    simp [P,symbol,hamiltonian,scale,sub_smul]
  calc
    _ = U r * (P s-P r) * U s := by
      rw [mul_sub,sub_mul,mul_assoc (U r) (P s),(A.scale s|>.resolvent_inverse hm ξ).1,
        (A.scale r|>.resolvent_inverse hm ξ).2,one_mul,mul_one]
    _ = _ := by rw [hP,mul_smul_comm,smul_mul_assoc]

theorem GradedHopping.interpolation_bound (A : GradedHopping ι) {m : ℝ} (hm : 0 < m) (ξ r s : ℝ) :
    ‖(A.scale r).resolvent m ξ - (A.scale s).resolvent m ξ‖ ≤
      |s-r| *‖A.hop‖*(twoBandFrequencyBound m ξ)^2 := by
  rw [A.interpolation_difference hm,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  rw [show |s-r| *‖A.hop‖*(twoBandFrequencyBound m ξ)^2 = |s-r| *((twoBandFrequencyBound m ξ*‖A.hop‖)*twoBandFrequencyBound m ξ) by ring]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ _ := norm_mul_le _ _
    _ ≤ _ := mul_le_mul (norm_mul_le _ _) (le_refl _) (norm_nonneg _) (by positivity)
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right ((A.scale r).resolvent_bound hm _) (norm_nonneg _))
      ((A.scale s).resolvent_bound hm _) (norm_nonneg _) (by unfold twoBandFrequencyBound; positivity)

def GradedHopping.green (A : GradedHopping ι) (m ξ : ℝ) :=
  A.resolvent m ξ * (A.resolvent m ξ)ᴴ

private theorem GradedHopping.green_inverse (A : GradedHopping ι) {m : ℝ} (hm : 0 < m) (ξ : ℝ) :
    let D := (A.symbol m ξ)ᴴ * A.symbol m ξ
    A.green m ξ * D = 1 ∧ D * A.green m ξ = 1 := by
  let S := A.symbol m ξ
  let R := A.resolvent m ξ
  obtain ⟨hSR,hRS⟩ := A.resolvent_inverse hm ξ
  have h₁ : Rᴴ*Sᴴ = 1 := by simpa [R,S] using congrArg conjTranspose hSR
  have h₂ : Sᴴ*Rᴴ = 1 := by simpa [R,S] using congrArg conjTranspose hRS
  change R*Rᴴ*(Sᴴ*S) = 1 ∧ Sᴴ*S*(R*Rᴴ) = 1
  constructor
  · rw [←mul_assoc _ Sᴴ S,mul_assoc R Rᴴ,h₁,mul_one,hRS]
  · rw [←mul_assoc _ R Rᴴ,mul_assoc Sᴴ S,hSR,mul_one,h₂]

theorem GradedHopping.green_commutes_grading (A : GradedHopping ι) {m : ℝ} (hm : 0<m) (ξ : ℝ) :
    A.beta * A.green m ξ = A.green m ξ * A.beta := by
  let D := (A.symbol m ξ)ᴴ * A.symbol m ξ
  have hdo : A.beta*(A.hop*A.hop) = (A.hop*A.hop)*A.beta := by
    rw [←mul_assoc,A.odd,neg_mul,mul_assoc, A.odd,mul_neg,neg_neg,mul_assoc]
  have hd : A.beta*D = D*A.beta := by
    unfold D
    rw [A.symbol_square,A.hopHermitian.eq,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,hdo]
  obtain ⟨hG,hD⟩ := A.green_inverse hm ξ
  calc
    _ = A.green m ξ * D * A.beta * A.green m ξ := by rw [hG,one_mul]
    _ = _ := by rw [mul_assoc _ D _,←hd,←mul_assoc,mul_assoc _ D _,hD,mul_one]

theorem GradedHopping.green_bound (A : GradedHopping ι) {m : ℝ} (hm : 0<m) (ξ : ℝ) :
    ‖A.green m ξ‖ ≤ (twoBandFrequencyBound m ξ)^2 := by
  apply (norm_mul_le _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose,pow_two]
  exact mul_self_le_mul_self (norm_nonneg _) (A.resolvent_bound hm ξ)

/-- A grading-even matrix paired with an odd insertion has zero trace. -/
theorem GradedHopping.even_odd_trace (A : GradedHopping ι) (G V : Matrix ι ι ℂ)
    (hG : A.beta*G=G*A.beta) (hV : A.beta*V=-(V*A.beta)) : (G*V).trace=0 := by
  have he : A.beta*(G*V)*A.beta = -(G*V) := by
    rw [←mul_assoc A.beta G V,hG,mul_assoc G A.beta V,hV,mul_neg,neg_mul,mul_assoc G (V*A.beta),mul_assoc,A.involution,mul_one]
  have ht := congrArg Matrix.trace he
  rw [trace_mul_cycle,A.involution,one_mul,trace_neg] at ht
  linear_combination (norm := ring_nf) ht/2

/-- In a single spatial contact the complete slot trace loses its potentially
nonintegrable `iξ` numerator exactly. -/
theorem GradedHopping.contact_trace (A : GradedHopping ι) {m : ℝ} (hm : 0<m) (ξ : ℝ)
    (V : Matrix ι ι ℂ) (hV : A.beta*V=-(V*A.beta)) :
    (A.resolvent m ξ*V).trace = (A.green m ξ * A.hamiltonian m * V).trace := by
  have hR : A.resolvent m ξ = A.green m ξ * (A.symbol m ξ)ᴴ := by
    rw [green,mul_assoc,←conjTranspose_mul,(A.resolvent_inverse hm ξ).1,conjTranspose_one,mul_one]
  rw [hR,A.symbol_adjoint,mul_add,mul_smul_comm,mul_one,add_mul,smul_mul_assoc,trace_add,trace_smul,
    A.even_odd_trace _ _ (A.green_commutes_grading hm _) hV,smul_zero,zero_add]

theorem graded_slot_trace_norm (B : Matrix ι ι ℂ) : ‖B.trace‖ ≤ (Fintype.card ι:ℝ)*‖B‖ := by
  have h (i : ι) : ‖B i i‖ ≤ ‖B‖ := by
    let u := EuclideanSpace.single i (1:ℂ)
    let w := WithLp.toLp 2 (B *ᵥ u.ofLp)
    have hB := Matrix.l2_opNorm_mulVec B u
    rw [show ‖u‖=1 by simp [u],mul_one] at hB
    have he : w i = B i i := by
      change (B *ᵥ Pi.single i (1:ℂ)) i = _
      rw [mulVec_single_one]
      rfl
    rw [←he]
    exact (PiLp.norm_apply_le w i).trans hB
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq (by simp))

theorem GradedHopping.contact_bound (A : GradedHopping ι) {m : ℝ} (hm : 0<m) (ξ : ℝ)
    (V : Matrix ι ι ℂ) (hV : A.beta*V=-(V*A.beta)) :
    ‖(A.resolvent m ξ*V).trace‖ ≤
      (Fintype.card ι:ℝ)*‖A.hamiltonian m‖*‖V‖*(twoBandFrequencyBound m ξ)^2 := by
  rw [A.contact_trace hm _ _ hV]
  apply (graded_slot_trace_norm _).trans
  have hn := (norm_mul_le (A.green m ξ * A.hamiltonian m) V).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (A.green_bound hm _) (norm_nonneg _))) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)).trans_eq (by ring)

end UV.SectorPlane
