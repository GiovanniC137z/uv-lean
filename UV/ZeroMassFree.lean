import UV.ZeroMassPositive
import UV.InvariantMassChannels
import Mathlib.MeasureTheory.Function.L2Space

/-! The free graph is multiplication by the exact squared rest mass in each channel. All functions live on the full channel measure, independent of the choice of the prepared vector. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open UV.InvariantMass
variable {Ω : Type} [MeasurableSpace Ω] {gap : ℝ}

abbrev State (μ : Measure Ω) := Lp ℂ 2 μ

def multiplication (μ : Measure Ω) (d : Ω → ℝ) (x y : State μ) :=
  ∀ᵐ k ∂μ,y k = (d k:ℂ)*x k

theorem mult_onto (μ : Measure Ω) {d : Ω → ℝ} (hd : Measurable d)
    (hp : 0<gap) (hl : ∀ k,gap ≤ d k)
    (t : ℝ) (ht : 0 ≤ t) (f : State μ) :
    ∃ x,multiplication μ d x (f-(t:ℂ) • x) := by
  let r := fun k => Complex.ofReal ((d k+t)⁻¹)
  have hr : Measurable r := Complex.continuous_ofReal.measurable.comp (hd.add_const t).inv
  have hx : MemLp (fun k => r k * f k) 2 μ := by
    refine (Lp.memLp f).of_le_mul (hr.aestronglyMeasurable.mul (Lp.memLp f).1)
      (c:=gap⁻¹) ?_
    apply ae_of_all
    intro k
    have hu := (hl k).trans (le_add_of_nonneg_right ht)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp only [r]
    rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (hp.le.trans hu))]
    exact inv_anti₀ hp hu
  let x := hx.toLp _
  refine ⟨x,?_⟩
  unfold multiplication
  filter_upwards [Lp.coeFn_sub f ((t:ℂ) • x),Lp.coeFn_smul (t:ℂ) x,hx.coeFn_toLp] with k hk hk' he
  have hn : ((d k:ℂ)+(t:ℂ)) ≠ 0 := by
    exact_mod_cast (add_pos_of_pos_of_nonneg (hp.trans_le (hl k)) ht).ne'
  change x k = r k * f k at he
  rw [hk,Pi.sub_apply,hk',Pi.smul_apply,smul_eq_mul,he]
  dsimp only [r]
  rw [Complex.ofReal_inv,Complex.ofReal_add]
  field_simp
  ring

theorem mult_lower {μ : Measure Ω} {d : Ω → ℝ} (hl : ∀ k,gap≤d k)
    {x y : State μ} (h : multiplication μ d x y) :
    gap*‖x‖^2 ≤ (⟪y,x⟫_ℂ).re := by
  have h₁ := L2.integrable_inner (𝕜:=ℂ) x x
  have h₂ := L2.integrable_inner (𝕜:=ℂ) y x
  change gap*‖x‖^2 ≤ RCLike.re ⟪y,x⟫_ℂ
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,L2.inner_def,
    ←integral_re h₁,←integral_re h₂,←integral_const_mul]
  apply integral_mono_ae (h₁.re.const_mul gap) h₂.re
  filter_upwards [h] with k hk
  change gap * (⟪x k,x k⟫_ℂ).re ≤ (⟪y k,x k⟫_ℂ).re
  rw [hk,←smul_eq_mul (d k:ℂ) (x k),inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right (hl k) (by rw [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow,Complex.ofReal_re]; positivity)

def free (μ : Measure Ω) {d : Ω → ℝ} (hd : Measurable d)
    (hp : 0<gap) (hl : ∀ k,gap ≤ d k) : Massive (State μ) gap where
  pos := hp
  graph := multiplication μ d
  single := by
    intro x y z h k
    apply Lp.ext
    filter_upwards [h,k] with i hi ki using hi.trans ki.symm
  add := by
    intro x y u v h k
    unfold multiplication
    filter_upwards [Lp.coeFn_add x u,Lp.coeFn_add y v,h,k] with i hx hy hi hi'
    rw [hx,hy,Pi.add_apply,Pi.add_apply,hi,hi',mul_add]
  mul := by
    intro a x y h
    unfold multiplication
    filter_upwards [Lp.coeFn_smul a x,Lp.coeFn_smul a y,h] with i hx hy hi
    rw [hx,hy,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hi,mul_left_comm]
  symm := by
    intro x y u v h k
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h,k] with i hi hi'
    rw [hi,hi',←smul_eq_mul,←smul_eq_mul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  lower := mult_lower hl
  onto := mult_onto μ hd hp hl

def freeMass (μ : Measure Channels) (J : RestChart) {m : ℝ} (hm : 0<m) :
    Massive (State μ) (4*m^2) :=
  free μ (mass_measurable J m) (by positivity) (mass_gap J hm)

end UV.MassShell