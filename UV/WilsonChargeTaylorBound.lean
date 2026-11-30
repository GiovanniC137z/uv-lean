import UV.WilsonChargeSmoothFredholm

/-! Cauchy estimates for real charge derivatives use only a finite
polynomial in the sample's marked norms. The exponential constant
depends on the unmarked, uniformly bounded operator. -/
noncomputable section
namespace UV.WilsonCharge
open Real Matrix Finset Filter Set Metric
open scoped Topology Matrix.Norms.Frobenius
variable {I : Type*} [DecidableEq I]

def markScale (D : ℕ→ℝ) (n : ℕ) := 1+∑ k∈range n,D (k+1)
def responseConstant (b : ℝ) (n : ℕ) := (n.factorial:ℝ)*Real.exp ((b+1)+(b+1)^2/2)

private theorem cut_weight_bound (s : Finset I) (u : TraceKernel I) :
    ‖restoredCut s u‖≤Real.exp (‖u‖+‖u‖^2/2) := by
  rw [restoredCut,norm_mul,Complex.norm_exp,Real.exp_add]
  apply mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (norm_fst_le _))) _ (norm_nonneg _) (Real.exp_pos _).le
  apply (regularized_det_bound _).trans (Real.exp_le_exp.mpr _)
  rw [←frobenius_square]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((hs_section_norm _ _).trans (norm_snd_le _)) 2) (by norm_num)

private theorem taylor_on_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ→E} {x : ℝ} (n : ℕ) {D : ℕ→ℝ} (bd : ∀ k,‖iteratedDeriv k f x‖≤D k)
    {z : ℂ} (hz : ‖z‖=(markScale D n)⁻¹) : ‖sourceTaylor f x n z‖≤D 0+1 := by
  let B := markScale D n
  have ds (k : ℕ) : 0≤D k := (norm_nonneg _).trans (bd k)
  have bl : 1≤B := by dsimp [B,markScale]; linarith only [sum_nonneg (s:=range n) (fun k _ => ds (k+1))]
  have bp : 0<B := zero_lt_one.trans_le bl
  have small : ‖z‖≤1 := hz.trans_le (inv_le_one_of_one_le₀ bl)
  have power (k : ℕ) : ‖z‖^(k+1)≤‖z‖ :=
    (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) small) (norm_nonneg z)).trans_eq (one_mul _)
  have scalar (k : ℕ) : ‖(((k+1).factorial:ℂ)⁻¹)*z^(k+1)‖≤B⁻¹ := by
    rw [norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
    apply (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (k+1)))).trans
    exact (power k).trans_eq hz
  rw [sourceTaylor,sum_range_succ']
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,mul_one,one_smul,iteratedDeriv_zero]
  apply (norm_add_le ..).trans
  have ts : (∑ i∈range n,‖(((((i+1).factorial:ℂ)⁻¹)*z^(i+1)) • iteratedDeriv (i+1) f x)‖)≤B⁻¹*(∑ i∈range n,D (i+1)) := by
    rw [mul_sum]
    exact sum_le_sum (fun k _ => by rw [norm_smul]; exact mul_le_mul (scalar k) (bd _) (norm_nonneg _) (inv_nonneg.mpr bp.le))
  have bs : B⁻¹*(∑ i∈range n,D (i+1))≤1 := by
    have le : (∑ i∈range n,D (i+1))≤B := by dsimp [B,markScale]; linarith
    exact (mul_le_mul_of_nonneg_left le (inv_nonneg.mpr bp.le)).trans_eq (inv_mul_cancel₀ bp.ne')
  exact (add_le_add ((norm_sum_le _ _).trans (ts.trans bs)) (show ‖f x‖≤D 0 from bd 0)).trans_eq (add_comm ..)

theorem real_charge_cauchy_bound {f : ℝ→TraceKernel I} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (x : ℝ) (n : ℕ) {D : ℕ→ℝ} (bd : ∀ k,‖iteratedDeriv k f x‖≤D k) :
    (∀ s,‖iteratedDeriv n (restoredCut s ∘ f) x‖≤responseConstant (D 0) n*markScale D n^n) ∧
    ‖iteratedDeriv n (restoredHS ∘ f) x‖≤responseConstant (D 0) n*markScale D n^n := by
  have bp : 0<markScale D n := by unfold markScale; linarith only [sum_nonneg (s:=range n) (fun k _ => (norm_nonneg _).trans (bd (k+1)))]
  have h0 : 0≤D 0 := (norm_nonneg _).trans (bd 0)
  have hc (s : Finset I) : ‖iteratedDeriv n (restoredCut s ∘ f) x‖≤responseConstant (D 0) n*markScale D n^n := by
    rw [real_cut_jet f hf n s x]
    let Q := sourceTaylor f x n
    let R := (D 0+1)+(D 0+1)^2/2
    have hol := ((cut_regular s).differentiable (by decide)).comp (source_taylor_holo f x n)
    have hh : ∀ z∈sphere (0:ℂ) (markScale D n)⁻¹,‖restoredCut s (Q z)‖≤Real.exp R := by
      intro z hz
      have h : ‖Q z‖≤D 0+1 := taylor_on_circle n bd (mem_sphere_zero_iff_norm.mp hz)
      apply (cut_weight_bound s _).trans (Real.exp_le_exp.mpr _)
      exact add_le_add h (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (by norm_num))
    have c := pole_cauchy_coefficient_bound (inv_pos.mpr bp) hol.differentiableOn hh n
    simp only [poleTaylorCoeff,norm_div,Complex.norm_natCast,inv_inv] at c
    have fn : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
    exact ((div_le_iff₀ fn).mp c).trans_eq (by unfold responseConstant; dsimp [R]; ring)
  exact ⟨hc,le_of_tendsto' ((((smooth_restored_weight hf).2.2 n).tendsto_at (a:=x) (mem_univ _)).norm) hc⟩

end UV.WilsonCharge
