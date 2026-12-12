import UV.ChordFinishUnits
import UV.FreeSlopeVacuum

/-! The common normalized real radial ground law. The weaker stretched
exponential from the charged Friedrichs eigen-equation already suffices. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open UV.SectorPlane.WilsonKernel
open scoped ComplexConjugate Matrix.Norms.L2Operator ContDiff Topology
local notation "V" => OSFourSpace
variable {d m : ℝ}

open ChordUnits
attribute [local instance] Measure.Subtype.measureSpace
variable {L κ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open UV.ContinueCollarHSIdentity (radialMeasure)

theorem density_cap {u : ℝ → ℝ} {a B : ℝ} (ha : 0<a) (hb : 0<B)
    (cap : ∀ r∈Ioc (0:ℝ) 1, u r^2≤B*exp (-a/r^3)) :
    ∃ K : ℝ, ∀ r : DepthPoint, ‖u r.val^2‖ ≤ K*(r.val^4*exp (-(a/2)*(r.val⁻¹)^3)) := by
  let c := a/2
  have hc : 0<c := half_pos ha
  refine ⟨B*((2:ℕ).factorial/c^2),fun r => ?_⟩
  let x := r.val
  have hx : 0<x := r.property.1
  have hi : 1≤x⁻¹ := (one_le_inv₀ hx).mpr r.property.2
  have h := pow_mul_exp_neg_le hc (pow_nonneg (inv_nonneg.mpr hx.le) 3) 2
  rw [←pow_mul] at h
  have le := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hi (by decide : 4≤3*2))
    (exp_pos _).le).trans h
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply (cap _ r.property).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le hb.le)
    (mul_nonneg (pow_nonneg hx.le _) (exp_pos _).le))
  have ex : -a/x^3 = -(c*(x⁻¹)^3) + -c*(x⁻¹)^3 := by unfold c; ring
  apply le_of_eq
  change B*exp (-a/x^3) = _*(x^4*exp (-c*(x⁻¹)^3))
  rw [ex,exp_add]; field_simp

omit [IsProbabilityMeasure P] in
theorem positive_multiplier {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {f : Y → ℝ} (hn : ∀ y, 0 ≤ f y) (mass : (∫ y,f y ∂μ)=1)
    {g : Y → ℂ} (hg : ∀ y, 0<(g y).re ∧ (g y).im=0)
    (hi : Integrable (fun y => f y • g y) μ) :
    0 < (∫ y, f y • g y ∂μ).re ∧ (∫ y, f y • g y ∂μ).im = 0 := by
  let W := fun y => f y • g y
  have hn' (y) : 0 ≤ (W y).re := by
    simp only [W,Complex.smul_re,smul_eq_mul]; exact mul_nonneg (hn y) (hg y).1.le
  constructor
  · have he : (∫ y,(W y).re ∂μ) = (∫ y,W y ∂μ).re := integral_re hi
    rw [←he]
    apply lt_of_le_of_ne (integral_nonneg hn')
    intro h
    have h0 : (fun y => (W y).re) =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hn' hi.re).mp h.symm
    have f0 : f =ᵐ[μ] 0 := h0.mono fun y hy => by
      change (f y • g y).re=0 at hy
      rw [Complex.smul_re,smul_eq_mul] at hy
      exact (mul_eq_zero.mp hy).resolve_right (hg y).1.ne'
    rw [integral_congr_ae f0] at mass
    norm_num at mass
  · have he : (∫ y,(W y).im ∂μ) = (∫ y,W y ∂μ).im := integral_im hi
    rw [←he]
    simp [W,Complex.real_smul,fun y => (hg y).2]

theorem partition {u : ℝ → ℝ} (norm : (∫ r,u r^2 ∂radialMeasure)=1)
    {U : ℝ → DepthPoint × Ω → ℂ}
    (h : SmoothVacuum P (fun r => u r.val^2) U) :
    let W := fun e (y : DepthPoint × Ω) => u y.1.val^2 • U e y
    let μ := volume.prod P
    let Z := fun e => ∫ y,W e y ∂μ
    Z 0 = 1 ∧ (∀ e, Integrable (W e) μ ∧ 0<(Z e).re ∧ (Z e).im=0) ∧
    ContDiff ℝ ∞ Z ∧ ∀ (n : ℕ) (e : ℝ),
      Integrable (fun y => iteratedDeriv n (fun v => W v y) e) μ ∧
      iteratedDeriv n Z e = ∫ y,iteratedDeriv n (fun v => W v y) e ∂μ := by
  intro W μ Z
  obtain ⟨pos,zero,smooth,jets⟩ := h
  have mass : (∫ y : DepthPoint × Ω,u y.1.val^2 ∂μ)=1 := by
    rw [integral_fun_fst (μ:=volume) (ν:=P) (fun r : DepthPoint => u r.val^2),
      integral_subtype measurableSet_Ioc (fun r => u r^2),norm]
    simp
  refine ⟨?_,fun e => ?_,smooth,jets⟩
  · dsimp only [Z,W]
    simp_rw [zero,Complex.real_smul,mul_one]
    rw [integral_complex_ofReal,mass,Complex.ofReal_one]
  · have hi : Integrable (W e) μ := by simpa only [W,iteratedDeriv_zero] using (jets 0 e).1
    exact ⟨hi,positive_multiplier μ (fun _ => sq_nonneg _) mass (pos e) hi⟩
end UV.RelativeSoft.Chord
