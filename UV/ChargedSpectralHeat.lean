import UV.ChargedComplexRadial
import UV.ContinueCollarBumpOperator
import UV.ContinueCollarWeightedOperator

/-! Spectral heat at positive time on the actual charged complex radial
space, and the compact bump used to test its weighted operator norm. -/

noncomputable section
open MeasureTheory Set Filter Real UV.CollarEigenmode UV.AdvanceCollarResonanceBump
open UV.ContinueCollarHSIdentity (radialMeasure RadialL2)
open scoped InnerProductSpace Topology
namespace UV.ChargedBridge

theorem charged_bump_spectral_energy (J : AngularCharge) (b : ChargedBasis J)
    (B : HilbertBasis b.index ℂ RadialL2) (hB : ∀ i, B i = radialComplexLift (b.basis i))
    {h : ℝ} (hh : 0<h) (h₂ : 2*h≤1) :
    HasSum (fun i => b.energy i*‖B.repr (radialBump h) i‖^2)
      (dirichletEnergy (J:ℤ) (resonanceBump h)) := by
  let u := resonanceBump h
  have hs := resonance_bump_smooth h
  let f := regularRadial u hs.continuous
  have hid : radialBump h = radialComplexLift f := by
    apply Lp.ext
    filter_upwards [radialBump_coe h,Complex.ofRealCLM.coeFn_compLpL f,
      regularRadial_coe u hs.continuous] with r hr hf hu
    change radialComplexLift f r = ((f r : ℝ) : ℂ) at hf
    rw [hr,hf,show f r = u r from hu]
  convert compact_core_spectral_energy J b u hs (resonance_bump_core hh h₂) using 1
  funext i
  rw [B.repr_apply_apply,hB,hid,radial_complex_inner,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem charged_spectral_heat (J : AngularCharge) (b : ChargedBasis J)
    (B : HilbertBasis b.index ℂ RadialL2) {t : ℝ} (ht : 0 < t) :
    ∃ T : RadialL2 →L[ℂ] RadialL2,
      (∀ i, T (B i) = (exp (-t*b.energy i) : ℂ) • B i) ∧
      (∀ x i, B.repr (T x) i = (exp (-t*b.energy i) : ℂ)*B.repr x i) ∧
      Function.Injective T := by
  classical
  let c := fun i => (exp (-t*b.energy i) : ℂ)
  have hsq (i) : ‖c i • B i‖^2 ≤ t⁻¹^2 * (b.energy i)⁻¹^2 := by
    have hE : 0 < b.energy i := (by positivity : 0 < 2+((J:ℤ):ℝ)^2).trans (b.classicalMode i).energy_floor
    have hnorm : ‖c i‖ = exp (-t*b.energy i) :=
      (Complex.norm_real _).trans (Real.norm_of_nonneg (exp_pos _).le)
    have hbound : exp (-t*b.energy i) ≤ (t*b.energy i)⁻¹ := by
      rw [neg_mul,exp_neg]
      exact inv_anti₀ (mul_pos ht hE) (by linarith [Real.add_one_le_exp (t*b.energy i)])
    rw [norm_smul,B.orthonormal.norm_eq_one,mul_one,hnorm]
    simpa only [mul_inv_rev,mul_pow,mul_comm] using pow_le_pow_left₀ (exp_pos _).le hbound 2
  obtain ⟨T,hcol,_⟩ := bounded_operator_of_sq_columns B (fun i => c i • B i)
    (Summable.of_nonneg_of_le (fun i => sq_nonneg _) hsq ((basis_square_trace J b).1.mul_left _))
  have hact (x) (i : b.index) : B.repr (T x) i = c i*B.repr x i := by
    let L := innerSL ℂ (B i)
    have h₁ := (B.hasSum_repr x).mapL (L.comp T)
    have h₂ := (B.hasSum_repr x).mapL (c i • L)
    have hc (k : b.index) : (L.comp T) (B k) = (c i • L) (B k) := by
      change inner ℂ (B i) (T (B k)) = c i * inner ℂ (B i) (B k)
      rw [hcol,inner_smul_right,(orthonormal_iff_ite.mp B.orthonormal) i k]
      split <;> simp_all
    have h₃ : HasSum (fun k => B.repr x k • (c i • L) (B k)) ((L.comp T) x) := by
      simpa only [map_smul,hc] using h₁
    simpa only [B.repr_apply_apply] using h₃.unique (by simpa only [map_smul] using h₂)
  refine ⟨T,hcol,hact,fun {x y} hxy => B.repr.injective (lp.ext (funext fun i => ?_))⟩
  have h := congrArg (fun z => B.repr z i) hxy
  change B.repr (T x) i = B.repr (T y) i at h
  rw [hact,hact] at h
  exact mul_left_cancel₀ (show c i ≠ 0 by simp [c]) h

end UV.ChargedBridge
