import UV.WilsonChargeHSFamily

/-! Directional Taylor estimates and the bounded complex Fréchet
derivative of the unrestricted physical Fredholm weight. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter Real Metric Set
open scoped ENNReal Topology Matrix.Norms.Frobenius
variable {I : Type*} [DecidableEq I]

private def entryFunctional (i j : I) : HSKernel I→L[ℂ]ℂ :=
  LinearMap.mkContinuous
    ({toFun := fun a => matrixEntry a i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl} : HSKernel I→ₗ[ℂ]ℂ)
    1 (fun a => (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) a (i,j)).trans_eq (one_mul _).symm)

theorem hs_cut_differentiable (s : Finset I) :
    Differentiable ℂ (fun a : HSKernel I => regularizedDet (hsSection s a)) := by
  have eval (i j : I) : Differentiable ℂ (fun a : HSKernel I => matrixEntry a i j) :=
    (entryFunctional i j).differentiable
  have prodD (q : Finset s) (f : s→HSKernel I→ℂ) (hf : ∀ i,Differentiable ℂ (f i)) :
      Differentiable ℂ (fun x => ∏ i ∈ q,f i x) := by
    induction q using Finset.induction_on with
    | empty => simp
    | insert i q hi ih =>
      simp only [prod_insert hi]
      exact (hf i).mul ih
  simp only [regularizedDet,det_apply,trace,Matrix.diag,Matrix.add_apply,hsSection,fourierSection]
  apply Differentiable.mul
  · apply Differentiable.fun_sum
    intro σ _
    apply Differentiable.const_smul
    apply prodD
    exact fun i => (eval (σ i) i).const_add _
  · apply Differentiable.cexp
    apply Differentiable.neg
    apply Differentiable.fun_sum
    exact fun i _ => eval (i:I) i

def direction (a b : HSKernel I) := deriv (fun z : ℂ => hsDet (a+z • b)) 0

omit [DecidableEq I] in
private theorem affine_entries (a b : HSKernel I) (i j : I) :
    DifferentiableOn ℂ (fun z : ℂ => matrixEntry (a+z • b) i j) univ := by
  change DifferentiableOn ℂ (fun z : ℂ => a (i,j)+z*b (i,j)) _
  fun_prop

theorem hs_cut_derivative_limit (a b : HSKernel I) :
    Tendsto (fun s => fderiv ℂ (fun u : HSKernel I => regularizedDet (hsSection s u)) a b)
      atTop (𝓝 (direction a b)) := by
  have cont : Continuous (fun z : ℂ => a+z • b) := by fun_prop
  have h := ((hs_holomorphic_derivatives isOpen_univ cont.continuousOn (affine_entries a b)).2 1).tendsto_at (a:=0) (mem_univ _)
  simp only [iteratedDeriv_one] at h
  apply h.congr
  intro s
  have line : HasDerivAt (fun z : ℂ => a+z • b) b 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℂ)).smul_const b).const_add a)
  have df := (hs_cut_differentiable s a).hasFDerivAt
  simpa using (df.comp_hasDerivAt_of_eq 0 line (by simp)).deriv

theorem hs_direction_bound (a b : HSKernel I) :
    ‖direction a b‖≤Real.exp ((‖a‖+1)^2/2)*‖b‖ := by
  by_cases zero : b=0
  · simp [zero,direction]
  have pos := norm_pos_iff.mpr zero
  have est := hs_directional_coefficient a b (inv_pos.mpr pos) 1
  simpa only [poleTaylorCoeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one,
    inv_mul_cancel₀ pos.ne',inv_inv,pow_one,direction] using est

def hsFirstDerivative (a : HSKernel I) : HSKernel I→L[ℂ]ℂ :=
  let L : HSKernel I→ₗ[ℂ]ℂ := {
    toFun := direction a
    map_add' := fun b c => tendsto_nhds_unique (hs_cut_derivative_limit a (b+c))
      (by simpa only [map_add] using (hs_cut_derivative_limit a b).add (hs_cut_derivative_limit a c))
    map_smul' := fun z b => tendsto_nhds_unique (hs_cut_derivative_limit a (z • b))
      (by simpa only [map_smul] using (hs_cut_derivative_limit a b).const_smul z) }
  L.mkContinuous (Real.exp ((‖a‖+1)^2/2)) (hs_direction_bound a)

/-- A single baseline-dependent constant bounds the remainder at every
Taylor order throughout the unit Hilbert–Schmidt ball. -/
theorem hs_directional_remainder (a b : HSKernel I) (hb : ‖b‖<1) (n : ℕ) :
    ‖hsDet (a+b) - ∑ k ∈ range (n+1), poleTaylorCoeff (fun z : ℂ => hsDet (a+z • b)) k‖ ≤
      Real.exp ((‖a‖+1)^2/2)*‖b‖^(n+1)/(1-‖b‖) := by
  by_cases zero : b=0
  · subst b
    simp only [smul_zero,add_zero,norm_zero,zero_pow (Nat.succ_ne_zero n),mul_zero,div_eq_mul_inv,zero_mul]
    rw [sum_eq_single 0]
    · simp [poleTaylorCoeff]
    · intro k _ hk
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have zeroD (k : ℕ) : iteratedDeriv k (fun _ : ℂ => (0:ℂ))=0 := by
        induction k with
        | zero => rfl
        | succ k ih => rw [iteratedDeriv_succ,ih]; simp
      simp [poleTaylorCoeff,iteratedDeriv_succ',zeroD]
    · simp
  have pos := norm_pos_iff.mpr zero
  have cont : Continuous (fun z : ℂ => a+z • b) := by fun_prop
  have hol := (hs_holomorphic_derivatives isOpen_univ cont.continuousOn (affine_entries a b)).1
  have bound (z : ℂ) (hz : z∈ball (0:ℂ) ‖b‖⁻¹) :
      ‖hsDet (a+z • b)‖≤Real.exp ((‖a‖+1)^2/2) := by
    have hzb : ‖z‖*‖b‖ ≤ 1 := (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le pos.le).trans_eq (inv_mul_cancel₀ pos.ne')
    apply (hs_det_bound _).trans
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (norm_add_le ..).trans (by simpa only [norm_smul] using add_le_add_left hzb ‖a‖)
  simpa only [one_smul] using pole_taylor_remainder pos hb (hol.mono (subset_univ _)) bound n

/-- The cutoff limit is differentiable as a function of all its
Hilbert–Schmidt entries at once. -/
theorem hs_det_hasFDerivAt (a : HSKernel I) : HasFDerivAt hsDet (hsFirstDerivative a) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  let C := Real.exp ((‖a‖+1)^2/2)
  have hC : 0<C := Real.exp_pos _
  filter_upwards [Metric.ball_mem_nhds (0:HSKernel I) (lt_min (by norm_num : (0:ℝ)<1/2)
    (div_pos hε (mul_pos (by norm_num : (0:ℝ)<2) hC)))] with b hb
  have near := lt_min_iff.mp (mem_ball_zero_iff.mp hb)
  have hn : ‖b‖<1 := by linarith only [near.1]
  have rem := hs_directional_remainder a b hn 1
  have main : ‖hsDet (a+b)-hsDet a-hsFirstDerivative a b‖ ≤ C*‖b‖^2/(1-‖b‖) := by
    simpa [poleTaylorCoeff,Finset.sum_range_succ,hsFirstDerivative,direction,sub_sub] using rem
  refine main.trans ((div_le_iff₀ (sub_pos.mpr hn)).mpr ?_)
  have e := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hC)).mp near.2
  have mul := mul_le_mul_of_nonneg_right e.le (norm_nonneg b)
  have mul' := mul_le_mul_of_nonneg_left near.1.le (mul_nonneg hε.le (norm_nonneg b))
  nlinarith only [mul,mul']

end UV.WilsonCharge
