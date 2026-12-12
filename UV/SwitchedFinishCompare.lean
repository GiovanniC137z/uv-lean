import UV.SwitchedFinishBarrier
/-! Comparison for nonnegative cone supersolutions, passing through
arbitrarily fine steps of the exact heat, without differentiating
a pointwise representative of the kernel. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge UV.OpticalCurrentCone
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal NNReal Topology
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
private abbrev u := neutralEigenfunction neutralFrequency
private abbrev E := neutralFrequency^2
private abbrev G := complexNeutralGreen
private abbrev P := neutralFriedrichsHeat

open private cone_iff_radial_ae from UV.NeutralTipHeatKernel
open private strong_diff from UV.SelectionFinishGenerator
open private heat_norm from UV.NeutralFinishProduct
private local instance : Nontrivial RadialL2 := ⟨⟨neutralPreparedMode,0,fun h => by
  have h1 := neutral_prepared_mode_unit
  rw [h,norm_zero] at h1
  norm_num at h1⟩⟩

private theorem pair_pos {w v:RadialL2} (hw:radiallyNonnegative w) (hv:radiallyNonnegative v) :
    0≤(⟪w,v⟫).re := by
  rw [L2.inner_def,←RCLike.re_eq_complex_re,←integral_re (L2.integrable_inner (𝕜:=ℂ) w v)]
  apply integral_nonneg_of_ae
  filter_upwards [(cone_iff_radial_ae w).mp hw,(cone_iff_radial_ae v).mp hv] with r a b
  simp only [RCLike.inner_apply,RCLike.re_eq_complex_re,Complex.mul_re,Complex.conj_re,b.2,
    zero_mul,sub_zero]
  exact mul_nonneg b.1 a.1

private theorem positive_steps {h:ℝ} (hh:0<h) (n:ℕ) :
    (∀ y:RadialL2,radiallyNonnegative y → radiallyNonnegative ((P h ^ n) y)) ∧
    (∀ y:RadialL2, ‖(P h ^ n) y‖≤‖y‖) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    refine ⟨fun y hy=>neutral_friedrichs_heat_nonnegative hh (ih.1 y hy),fun y=>?_⟩
    have b : ‖P h‖≤1 := heat_norm hh ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive)
    rw [ContinuousLinearMap.mul_apply]
    simpa only [one_mul] using ((P h).le_of_opNorm_le b ((P h ^ n) y)).trans (mul_le_mul_of_nonneg_left
      (ih.2 y) (show (0:ℝ)≤1 by norm_num))

private theorem compare_step {w x f:RadialL2} {h b:ℝ} (hh:0<h) (hw:radiallyNonnegative w)
    (hx:radiallyNonnegative x) (hf:radiallyNonnegative (f+b • x)) (n:ℕ) :
    let y := f-h⁻¹ • (x-P h x)
    (⟪w,(P h ^ (n+1)) x⟫).re ≤ exp (h*b)*(⟪w,(P h ^ n) x⟫).re+h*(‖w‖*‖y‖) := by
  intro y
  let Q := P h ^ n
  have e : P h x=x-h • f+h • y := by
    unfold y
    rw [smul_sub,smul_inv_smul₀ hh.ne']
    abel
  obtain ⟨pos,ctr⟩ := positive_steps hh n
  have a := pair_pos hw (pos _ hf)
  have m := mul_le_mul_of_nonneg_right (add_one_le_exp (h*b)) (pair_pos hw (pos _ hx))
  have q := (Complex.re_le_norm ⟪w,Q y⟫).trans
    ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (ctr y) (norm_nonneg _)))
  rw [pow_succ,ContinuousLinearMap.mul_apply,e]
  change (⟪w,Q _⟫).re ≤ _
  change 0≤(⟪w,Q _⟫).re at a
  simp only [map_add,map_sub,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,inner_add_right,
    inner_sub_right,inner_smul_right,Complex.add_re,Complex.sub_re,RCLike.ofReal_eq_complex_ofReal,Complex.re_ofReal_mul] at a ⊢
  dsimp only [Q] at *
  linarith only [m,mul_nonneg hh.le a,mul_le_mul_of_nonneg_left q hh.le]

private theorem compare_iterate {w x f:RadialL2} {h b:ℝ} (hh:0<h) (hb:0≤b)
    (hw:radiallyNonnegative w) (hx:radiallyNonnegative x) (hf:radiallyNonnegative (f+b • x)) (n:ℕ) :
    (⟪w,(P h ^ n) x⟫).re ≤ exp (n*h*b)*((⟪w,x⟫).re+n*h*(‖w‖*‖f-h⁻¹ • (x-P h x)‖)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (compare_step hh hw hx hf n).trans
    refine (add_le_add_right (mul_le_mul_of_nonneg_left ih (exp_pos _).le) _).trans ?_
    rw [Nat.cast_succ,show (n+1:ℝ)*h*b=h*b+n*h*b by ring,exp_add]
    have ex : 1≤exp (h*b)*exp (n*h*b) := by rw [←exp_add];exact one_le_exp_iff.mpr (by positivity)
    linarith only [mul_le_mul_of_nonneg_right ex
      (show 0≤h*(‖w‖*‖f-h⁻¹ • (x-P h x)‖) by positivity)]

theorem switched_heat_comparison {w f:RadialL2} {t b:ℝ} (ht:0<t) (hb:0≤b)
    (hw:radiallyNonnegative w) (hx:radiallyNonnegative (G f)) (dense:f∈closure (range G))
    (hf:radiallyNonnegative (f+b • G f)) :
    (⟪w,P t (G f)⟫).re ≤ exp (t*b)*(⟪w,G f⟫).re := by
  let h (n:ℕ) := t/(n+1:ℝ)
  have p (n):0<h n := by unfold h;positivity
  have z : Tendsto h atTop (𝓝 0) := by
    simpa only [h,mul_one_div,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
  have l := (strong_diff h p z f dense).const_sub f
  have a := ((l.norm.const_mul ‖w‖).const_mul t).const_add (⟪w,G f⟫).re |>.const_mul (exp (t*b))
  simp only [sub_self,norm_zero,mul_zero,add_zero] at a
  apply ge_of_tendsto a
  apply Eventually.of_forall
  intro n
  have times : ((n+1:ℕ):ℝ)*h n=t := by unfold h;push_cast;field_simp
  have rep (k:ℕ) : P (↑(k+1:ℕ)*h n)=P (h n)^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,pow_succ,←ih]
      exact neutral_friedrichs_heat_semigroup (by positivity) (p _)
  have eq := rep n
  rw [times] at eq
  have g := compare_iterate (p n) hb hw hx hf (n+1)
  rw [times,←eq] at g
  exact g
end UV.OpticalPairVolume
