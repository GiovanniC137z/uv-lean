import UV.CTRootedVacuum
import Mathlib.Tactic

/-! Spectral readouts on the Euclidean sector plane. The real radial
coordinate q and its unit Clifford direction are kept separate. The
two spin blocks use opposite signed arguments of one positive measure. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Real Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

def spinPole (q r : ℝ) := ((r:ℂ)+Complex.I*q)⁻¹

private theorem denom_ne {q : ℝ} (hq : q≠0) (r : ℝ) : (r:ℂ)+Complex.I*q≠0 := by
  intro h
  have h' := congrArg Complex.im h
  simp at h'
  exact hq h'

theorem pole_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {q : ℝ} (hq : q≠0) :
    Integrable (spinPole q) μ := by
  apply (integrable_const (|q|⁻¹)).mono' (by unfold spinPole; exact
    (by fun_prop : Measurable _).aestronglyMeasurable)
  filter_upwards with r
  rw [spinPole,norm_inv]
  apply inv_anti₀ (abs_pos.mpr hq)
  all_goals simpa using Complex.abs_im_le_norm ((r:ℂ)+Complex.I*q)

def rawPole (q c : ℝ) := (1+Complex.I*q*c)⁻¹
def lawPole (μ : Measure ℝ) (q : ℝ) := ∫ r, spinPole q r ∂μ

theorem endpoint_block {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hn : ∀ᵐ c ∂μ, c≠0) {q : ℝ} (hq : q≠0) :
    (∫ c, rawPole q c ∂μ) = 1 + (-Complex.I * q) * lawPole (μ.map Inv.inv) q := by
  have mi : Measurable (Inv.inv : ℝ→ℝ) := by fun_prop
  have i : Integrable (fun c => spinPole q c⁻¹) μ :=
    (pole_integrable (μ:=μ.map Inv.inv) hq).comp_measurable mi
  unfold lawPole
  have e : (1:ℂ)=(∫ _ : ℝ, (1:ℂ) ∂μ) := by simp
  conv_rhs => lhs; rw [e]
  rw [integral_map mi.aemeasurable (pole_integrable hq).aestronglyMeasurable,
    ←integral_const_mul]
  rw [←integral_add (integrable_const _) (i.const_mul _)]
  apply integral_congr_ae
  filter_upwards [hn] with c hc
  have h : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  have h' : (1+Complex.I*q*c:ℂ) ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp [Complex.mul_re,Complex.mul_im] at this
  have hd := denom_ne hq c⁻¹
  unfold rawPole spinPole
  field_simp
  push_cast
  field_simp
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

def blocks (Γ : M) (p n : ℂ) : M :=
  (p/2) • (1+Γ) + (n/2) • (1-Γ)

def diracSlice (Γ : M) (q r : ℝ) : M :=
  (((q:ℂ)^2+(r:ℂ)^2)⁻¹) • ((r:ℂ) • (1:M) - (Complex.I*q) • Γ)

omit [Fintype ι] in
theorem pole_blocks (Γ : M) {q : ℝ} (hq : q≠0) (r : ℝ) :
    blocks Γ (spinPole q r) (spinPole (-q) r) = diracSlice Γ q r := by
  have he : ((q:ℂ)^2+(r:ℂ)^2) =
      ((r:ℂ)+Complex.I*q)*((r:ℂ)+Complex.I*((-q:ℝ):ℂ)) := by
    push_cast; ring_nf; simp [Complex.I_sq]
  ext i j
  simp only [blocks,diracSlice,spinPole,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,he]
  have hp := denom_ne hq r
  have hm := denom_ne (neg_ne_zero.mpr hq) r
  field_simp
  push_cast; ring

/-- The two scalar spectral-resolvent blocks at opposite axial
frequencies recombine into one signed mass integral. This equality
also holds for measures with both signs of mass in the same block. -/
theorem spin_spectrum (Γ : M) {μ : Measure ℝ} [IsFiniteMeasure μ]
    {q : ℝ} (hq : q≠0) :
    blocks Γ (lawPole μ q) (lawPole μ (-q)) = ∫ r, diracSlice Γ q r ∂μ := by
  have hp : Integrable (fun r => spinPole q r/2) μ := (pole_integrable hq).div_const _
  have hm : Integrable (fun r => spinPole (-q) r/2) μ :=
    (pole_integrable (neg_ne_zero.mpr hq)).div_const _
  simp_rw [←pole_blocks Γ hq]
  unfold blocks lawPole
  rw [integral_add (hp.smul_const _) (hm.smul_const _),integral_smul_const,integral_smul_const,
    integral_div,integral_div]

/-- Write the raw spectral measure as its total mass A₀ times the
normalized law μ. Form the charged endpoint quotient using the actual
Clifford inverse, with the reciprocal law on both spin blocks. -/
theorem endpoint_spectrum {Γ : M} (hΓ : Γ*Γ=1) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hn : ∀ᵐ c ∂μ, c≠0) {q A₀ : ℝ} (hq : q≠0) (ha : 0<A₀) :
    let F := (A₀:ℂ) • blocks Γ (∫ c, rawPole q c ∂μ) (∫ c, rawPole (-q) c ∂μ)
    let ν := μ.map (fun c => c⁻¹)
    IsProbabilityMeasure ν ∧
      ((-Complex.I*q) • Γ)⁻¹ * ((A₀:ℂ)⁻¹ • (F - (A₀:ℂ) • (1:M))) =
        ∫ r, diracSlice Γ q r ∂ν := by
  intro F ν
  have hnq : (-Complex.I*q:ℂ)≠0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (by exact_mod_cast hq)
  have hna : (A₀:ℂ)≠0 := by exact_mod_cast ha.ne'
  have hi : ((-Complex.I*q) • Γ)⁻¹ = (-Complex.I*q:ℂ)⁻¹ • Γ := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,hΓ,mul_inv_cancel₀ hnq,one_smul]
  have hg (p n : ℂ) : Γ * (blocks Γ (1+-Complex.I*q*p) (1+-Complex.I*((-q:ℝ):ℂ)*n) - 1) =
      (-Complex.I*q) • blocks Γ p n := by
    simp only [blocks,mul_sub,mul_add,mul_smul_comm,mul_one,hΓ,smul_add,smul_sub,smul_smul]
    push_cast
    module
  have hmeas : Measurable (Inv.inv : ℝ→ℝ) := by fun_prop
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  refine ⟨inferInstance,?_⟩
  unfold F
  rw [hi,←smul_sub,inv_smul_smul₀ hna,endpoint_block hn hq,endpoint_block hn (neg_ne_zero.mpr hq),
    smul_mul_assoc,hg,inv_smul_smul₀ hnq,←spin_spectrum Γ hq]

/-- Subtracting the constant-mode contribution in the integrated
angular resolvent and dividing by X gives the scalar multiplier of
the spinor. The no-kernel property removes the c=0 exceptional set. -/
theorem angular_spin {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ᵐ c ∂μ, c≠0)
    {X : ℝ} (hX : 0<X) :
    (1-(∫ c, (1+X*c^2)⁻¹ ∂μ))/X = ∫ c, (X+(c⁻¹)^2)⁻¹ ∂μ := by
  have hi : Integrable (fun c => (1+X*c^2)⁻¹) μ := by
    refine (integrable_const 1).mono' ((by fun_prop : Measurable _).aestronglyMeasurable) (ae_of_all _ fun c => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [mul_nonneg hX.le (sq_nonneg c)])
  have e : (1:ℝ)=(∫ _ : ℝ, (1:ℝ) ∂μ) := by simp
  conv_lhs => lhs; lhs; rw [e]
  rw [←integral_sub (integrable_const _) hi,←integral_div]
  apply integral_congr_ae
  filter_upwards [hn] with c hc
  field_simp; ring


theorem rank_one_resolvent {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (lam : ℝ) {q : ℝ} (hq : q≠0) (g : ℝ→ℂ)
    (hg : ∀ᵐ r : ℝ ∂μ, ((r:ℂ)+Complex.I*q)*g r - lam*(∫ t, g t ∂μ)=1) :
    (1-lam*lawPole μ q) ≠ 0 ∧
      (∫ t, g t ∂μ) = lawPole μ q/(1-lam*lawPole μ q) := by
  have eq : (∫ t, g t ∂μ) = (1+lam*(∫ t, g t ∂μ))*lawPole μ q := by
    unfold lawPole
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hg] with r hr
    rw [spinPole,←div_eq_mul_inv,eq_div_iff (denom_ne hq r),mul_comm]
    exact sub_eq_iff_eq_add.mp hr
  have h : (∫ t, g t ∂μ)*(1-lam*lawPole μ q) = lawPole μ q := by
    linear_combination eq
  have hn : 1-lam*lawPole μ q≠0 := by
    intro e
    simp [e] at h
    rw [←h] at e
    simp at e
  exact ⟨hn,(eq_div_iff hn).mpr h⟩

theorem pole_zero_continuous {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℝ}
    (hm : 0<m) (gap : ∀ᵐ r ∂μ, m ≤ |r|) :
    ContinuousAt (lawPole μ) 0 ∧ lawPole μ 0 = ∫ r, (r:ℂ)⁻¹ ∂μ := by
  refine ⟨?_,by simp [lawPole,spinPole]⟩
  apply continuousAt_of_dominated (bound:=fun _ => m⁻¹)
  · filter_upwards with q
    exact (by unfold spinPole; fun_prop : Measurable (spinPole q)).aestronglyMeasurable
  · filter_upwards with q
    filter_upwards [gap] with r hr
    rw [spinPole,norm_inv]
    apply inv_anti₀ hm
    exact hr.trans (by simpa using Complex.abs_re_le_norm ((r:ℂ)+Complex.I*q))
  · exact integrable_const _
  · filter_upwards [gap] with r hr
    have hn := abs_pos.mp (hm.trans_le hr)
    unfold spinPole
    apply ContinuousAt.inv₀ (by fun_prop)
    simp [hn]

theorem reciprocal_gap {μ : Measure ℝ}
    (hn : ∀ᵐ c ∂μ, c≠0) {R : ℝ} (hb : ∀ᵐ c ∂μ, |c|≤R) :
    ∀ᵐ r ∂μ.map (Inv.inv : ℝ→ℝ), R⁻¹≤|r| := by
  apply (ae_map_iff (by fun_prop : Measurable (Inv.inv : ℝ→ℝ)).aemeasurable
    (by exact measurableSet_le measurable_const measurable_id.abs)).mpr
  filter_upwards [hn,hb] with c hc hc'
  rw [abs_inv]
  exact inv_anti₀ (abs_pos.mpr hc) hc'

end UV.MeasuredFinish
