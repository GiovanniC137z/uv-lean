import UV.WilsonChargeFredholm
import UV.PoleCertificates
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Unrestricted Fredholm continuity in the joint Hilbert–Schmidt
Fourier norm and holomorphic dependence on a complex source. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter Real Set
open scoped Topology Matrix.Norms.Frobenius
variable {I : Type*} [DecidableEq I]

abbrev HSKernel (I : Type*) := ℓ²(I×I,ℂ)

def matrixEntry (a : HSKernel I) (i j : I) := a (i,j)
def hsSection (s : Finset I) (a : HSKernel I) := fourierSection (matrixEntry a) s

omit [DecidableEq I] in
theorem matrix_entry_square (a : HSKernel I) :
    Summable (fun q : I×I => ‖matrixEntry a q.1 q.2‖^2) := by
  simpa using (lp.memℓp a).summable (by norm_num)

def hsDet (a : HSKernel I) := fredholmWeight (matrixEntry a) (matrix_entry_square a)

theorem hs_section_norm (s : Finset I) (a : HSKernel I) : ‖hsSection s a‖≤‖a‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_square,squareSum]
  have h := (matrix_entry_square a).sum_le_tsum (s ×ˢ s) (fun _ _ => sq_nonneg _)
  rw [sum_product] at h
  have eq : (∑' q : I×I, ‖matrixEntry a q.1 q.2‖^2)=‖a‖^2 := by
    simpa only [matrixEntry,Prod.mk.eta,ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (p:=2) (by norm_num) a).tsum_eq
  rw [←eq]
  convert h using 1
  change (∑ i : s, ∑ j : s, ‖matrixEntry a i j‖^2)=_
  rw [Finset.sum_coe_sort s (fun i : I => ∑ j : s, ‖matrixEntry a i j‖^2)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort s (fun j => ‖matrixEntry a i j‖^2)

theorem hs_cut_difference (s : Finset I) (a b : HSKernel I) :
    ‖regularizedDet (hsSection s a)-regularizedDet (hsSection s b)‖ ≤
      Real.exp ((‖b‖+‖a-b‖+1)^2/2)*‖a-b‖ := by
  have eq : hsSection s a-hsSection s b=hsSection s (a-b) := rfl
  apply (regularized_det_difference _ _).trans
  rw [eq]
  apply mul_le_mul _ (hs_section_norm _ _) (norm_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hs_section_norm s b,hs_section_norm s (a-b)]) 2

theorem hs_det_limit (a : HSKernel I) :
    Tendsto (fun s => regularizedDet (hsSection s a)) atTop (𝓝 (hsDet a)) :=
  full_fredholm_limit _ _

theorem hs_det_bound (a : HSKernel I) : ‖hsDet a‖≤Real.exp (‖a‖^2/2) := by
  apply le_of_tendsto' (hs_det_limit a).norm
  intro s
  apply (regularized_det_bound _).trans
  rw [←frobenius_square]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hs_section_norm s a) 2) (by norm_num))

theorem hs_det_difference (a b : HSKernel I) :
    ‖hsDet a-hsDet b‖ ≤ Real.exp ((‖b‖+‖a-b‖+1)^2/2)*‖a-b‖ :=
  le_of_tendsto' ((hs_det_limit a).sub (hs_det_limit b)).norm (fun s => hs_cut_difference s a b)

/-- The Fourier cutoff and the source can vary together around any
baseline, with no smallness requirement on the baseline norm. -/
theorem hs_det_joint {J : Type*} {l : Filter J} {s : J→Finset I} {a : J→HSKernel I} {b : HSKernel I}
    (cut : Tendsto s l atTop) (source : Tendsto a l (𝓝 b)) :
    Tendsto (fun j => regularizedDet (hsSection (s j) (a j))) l (𝓝 (hsDet b)) := by
  let d (j : J) := ‖a j-b‖
  have hd : Tendsto d l (𝓝 0) := by simpa [d] using (source.sub_const b).norm
  have big : Tendsto (fun j => Real.exp ((‖b‖+d j+1)^2/2)*d j) l (𝓝 0) := by
    simpa using ((((hd.const_add ‖b‖).add_const 1).pow 2).div_const 2).rexp.mul hd
  have small : Tendsto (fun j => regularizedDet (hsSection (s j) (a j))-regularizedDet (hsSection (s j) b)) l (𝓝 0) :=
    squeeze_zero_norm' (.of_forall (fun j => hs_cut_difference (s j) (a j) b)) big
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using small.add ((hs_det_limit b).comp cut)

theorem hs_det_continuous : Continuous (hsDet (I:=I)) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  have hd : Tendsto (fun a : HSKernel I => ‖a-b‖) (𝓝 b) (𝓝 0) := by simpa using (tendsto_id (x:=𝓝 b)).sub_const b |>.norm
  have big := ((((hd.const_add ‖b‖).add_const 1).pow 2).div_const 2).rexp.mul hd
  have small : Tendsto (fun a => hsDet a-hsDet b) (𝓝 b) (𝓝 0) :=
    squeeze_zero_norm' (.of_forall fun a => hs_det_difference a b) (by simpa using big)
  simpa only [sub_add_cancel,zero_add] using small.add_const (hsDet b)

theorem hs_locally_uniform {Z : Type*} [TopologicalSpace Z] {U : Set Z} {A : Z→HSKernel I}
    (cont : ContinuousOn A U) :
    TendstoLocallyUniformlyOn (fun s z => regularizedDet (hsSection s (A z))) (fun z => hsDet (A z)) atTop U := by
  apply WilsonSoft.locally_uniform_of_joint
  · intro z _; exact hs_det_limit _
  · intro z hz
    exact hs_det_joint tendsto_fst ((cont z hz).tendsto.comp tendsto_snd)

private theorem holomorphic_section {U : Set ℂ} {A : ℂ→HSKernel I}
    (entries : ∀ i j, DifferentiableOn ℂ (fun z => matrixEntry (A z) i j) U) (s : Finset I) :
    DifferentiableOn ℂ (fun z => regularizedDet (hsSection s (A z))) U := by
  simp only [regularizedDet,det_apply,trace,Matrix.diag,Matrix.add_apply,hsSection,fourierSection]
  apply DifferentiableOn.mul
  · apply DifferentiableOn.fun_sum
    intro σ _
    apply DifferentiableOn.const_smul
    apply DifferentiableOn.fun_finset_prod
    intro i _
    exact (entries _ _).const_add _
  · apply DifferentiableOn.cexp
    apply DifferentiableOn.neg
    exact DifferentiableOn.fun_sum (fun i _ => entries i i)

/-- Holomorphic source curves around arbitrary HS baselines admit
cutoff removal inside every derivative, locally uniformly in the source. -/
theorem hs_holomorphic_derivatives {U : Set ℂ} (hU : IsOpen U) {A : ℂ→HSKernel I}
    (cont : ContinuousOn A U) (entries : ∀ i j, DifferentiableOn ℂ (fun z => matrixEntry (A z) i j) U) :
    DifferentiableOn ℂ (fun z => hsDet (A z)) U ∧ ∀ n : ℕ,
      TendstoLocallyUniformlyOn (fun s => iteratedDeriv n (fun z => regularizedDet (hsSection s (A z))))
        (iteratedDeriv n (fun z => hsDet (A z))) atTop U := by
  have hol (s) := holomorphic_section entries s
  have loc :=  hs_locally_uniform cont
  refine ⟨loc.differentiableOn (.of_forall hol) hU,?_⟩
  have iter (s) (n : ℕ) : DifferentiableOn ℂ (iteratedDeriv n (fun z => regularizedDet (hsSection s (A z)))) U := by
    induction n with
    | zero => simpa using hol s
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv hU
  intro n
  induction n with
  | zero => simpa using loc
  | succ n ih =>
    simpa only [iteratedDeriv_succ,Function.comp_def] using ih.deriv (.of_forall (fun s => iter s n)) hU

/-- Exact Cauchy bound for every Taylor coefficient of an affine
Hilbert–Schmidt perturbation, including at large coupling. -/
theorem hs_directional_coefficient (a b : HSKernel I) {r : ℝ} (hr : 0<r) (n : ℕ) :
    ‖poleTaylorCoeff (fun z : ℂ => hsDet (a+z • b)) n‖ ≤
      Real.exp ((‖a‖+r*‖b‖)^2/2)*r⁻¹^n := by
  have cont : Continuous (fun z : ℂ => a+z • b) := by fun_prop
  have hol (i j) : DifferentiableOn ℂ (fun z : ℂ => matrixEntry (a+z • b) i j) univ := by
    change DifferentiableOn ℂ (fun z : ℂ => a (i,j)+z*b (i,j)) _
    fun_prop
  have H := (hs_holomorphic_derivatives isOpen_univ cont.continuousOn hol).1
  apply pole_cauchy_coefficient_bound hr (H.mono (subset_univ _)) _ n
  intro z hz
  apply (hs_det_bound _).trans
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simpa only [norm_smul,mem_sphere_zero_iff_norm.mp hz] using norm_add_le a (z • b)

end UV.WilsonCharge
