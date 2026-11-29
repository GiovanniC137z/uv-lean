import UV.RadialSingletHeat
import UV.ContinueNetworkSchwinger

/-! Short-time comparison for the actual four-dimensional lattice heat sum,
the weighted normal diagonal and the common Gamma proper time. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal
namespace UV.RadialSinglet

/-- Uniform two-sided bounds on a short-time trace, including its coefficient. -/
def HeatOrder (H : ℝ → ℝ) (p : ℕ) (T : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t ∈ Ioc (0 : ℝ) T,
    a / t ^ p ≤ H t ∧ H t ≤ b / t ^ p

/-- A measurable diagonal between multiples of the comparison kernel.
The comparison is only required at positive times and positive radii. -/
def DiagonalBounds (K P : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
    AEStronglyMeasurable (K t) (volume.restrict (Ioc 0 1)) ∧
    ∀ r ∈ Ioc (0 : ℝ) 1, a * P t r ≤ K t r ∧ K t r ≤ b * P t r

private theorem trace_comparison {K P : ℝ → ℝ → ℝ} {p : ℕ}
    (h : DiagonalBounds K P)
    (hc : ∀ t > 0, Continuous (P t)) (hn : ∀ t > 0, ∀ r > 0, 0 ≤ P t r)
    (ho : HeatOrder (radialTrace P) p 1) : HeatOrder (radialTrace K) p 1 := by
  obtain ⟨a,b,ha,hb,hK⟩ := h
  obtain ⟨u,v,hu,hv,hP⟩ := ho
  refine ⟨a*u,b*v,mul_pos ha hu,mul_pos hb hv,?_⟩
  intro t ht
  obtain ⟨hm,hB⟩ := hK t ht
  have hw : Continuous contactDensity := by unfold contactDensity; fun_prop
  let f := fun r => contactDensity r * P t r
  let g := fun r => contactDensity r * K t r
  have hf : IntegrableOn f (Ioc 0 1) := ((hw.mul (hc t ht.1)).intervalIntegrable 0 1).1
  have H r (hr : r ∈ Ioc (0 : ℝ) 1) : a * f r ≤ g r ∧ g r ≤ b * f r := by
    have hpos : 0 ≤ contactDensity r := mul_nonneg (by norm_num) (pow_nonneg hr.1.le _)
    obtain ⟨hl,hh⟩ := hB r hr
    simpa only [f,g,mul_left_comm a,mul_left_comm b] using
      And.intro (mul_le_mul_of_nonneg_left hl hpos) (mul_le_mul_of_nonneg_left hh hpos)
  have hg : IntegrableOn g (Ioc 0 1) := by
    apply (hf.const_mul b).mono' (hw.aestronglyMeasurable.mul hm)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hpos : 0 ≤ f r := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hr.1.le _)) (hn _ ht.1 _ hr.1)
    change ‖g r‖ ≤ b * f r
    rw [Real.norm_eq_abs,abs_of_nonneg ((mul_nonneg ha.le hpos).trans (H r hr).1)]
    exact (H r hr).2
  have hl := setIntegral_mono_on (hf.const_mul a) hg measurableSet_Ioc fun r hr => (H r hr).1
  have hh := setIntegral_mono_on hg (hf.const_mul b) measurableSet_Ioc fun r hr => (H r hr).2
  rw [integral_const_mul] at hl hh
  change a * (∫ r in Ioc (0:ℝ) 1, f r) ≤ _ at hl
  simp only [radialTrace,intervalIntegral.integral_of_le zero_le_one] at hP ⊢
  rw [mul_div_assoc,mul_div_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left (hP t ht).1 ha.le).trans hl,
    hh.trans (mul_le_mul_of_nonneg_left (hP t ht).2 hb.le)⟩

theorem singlet_heat_order {K : ℝ → ℝ → ℝ} (h : DiagonalBounds K radialProfile) :
    HeatOrder (radialTrace K) 2 1 := by
  apply trace_comparison h _ _ radialTrace_profile_bounds
  · intro t ht
    unfold radialProfile
    apply Continuous.inv₀
    · apply continuous_const.mul
      apply Continuous.rpow_const
      · fun_prop
      · intro r
        exact Or.inl (by positivity)
    · intro r
      positivity
  · intro t ht r _
    unfold radialProfile
    positivity

/-- For the full angular diagonal the spatially constant Gaussian comparison
integrates against exactly 248/244 units of contact density. -/
theorem full_angular_profile_trace (t : ℝ) :
    radialTrace (fun s _ => (s ^ 124)⁻¹) t = (248 / 244 : ℝ) / t ^ 124 := by
  unfold radialTrace contactDensity
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_pow]
  norm_num [div_eq_mul_inv]

theorem full_angular_heat_order {K : ℝ → ℝ → ℝ}
    (h : DiagonalBounds K (fun t _ => (t ^ 124)⁻¹)) :
    HeatOrder (radialTrace K) 124 1 := by
  apply trace_comparison h (fun _ _ => continuous_const) (fun _ ht _ _ => by positivity)
  exact ⟨248/244,248/244,by norm_num,by norm_num,fun t _ => by simp [full_angular_profile_trace]⟩

/-- All Fourier momenta of the four-torus, with the positive squared momentum
scale c set by its side length and the geometric diffusion length. -/
def torusTrace (c t : ℝ) : ℝ :=
  ∑' k : Fin 4 → ℤ, exp (-(c*t) * ∑ i, (k i : ℝ)^2)

def shortTime (c : ℝ) : ℝ := min 1 c⁻¹

theorem shortTime_pos {c : ℝ} (hc : 0 < c) : 0 < shortTime c :=
  lt_min zero_lt_one (inv_pos.2 hc)

theorem torus_heat_order {c : ℝ} (hc : 0 < c) : HeatOrder (torusTrace c) 2 (shortTime c) := by
  let θ := ContinueNormalHolonomy.normalTheta 1 0
  have hθ : 0 < θ := (sqrt_pos.2 (by positivity : 0 < π / 1)).trans_le (contact_theta_small zero_lt_one le_rfl).1
  refine ⟨(π/c)^2,(π/c)^2*θ^4,by positivity,by positivity,?_⟩
  intro t ht
  have hct := mul_pos hc ht.1
  have ht1 : c*t ≤ 1 := by
    calc
      c*t ≤ c*c⁻¹ := mul_le_mul_of_nonneg_left (ht.2.trans (min_le_right _ _)) hc.le
      _ = 1 := mul_inv_cancel₀ hc.ne'
  obtain ⟨hl,hu⟩ := contact_theta_small hct ht1
  have he : (√(π/(c*t)))^4 = (π/c)^2 / t^2 := by
    rw [show 4=2*2 by decide,pow_mul,sq_sqrt (by positivity)]
    ring
  rw [torusTrace,(contact_gaussian_sum hct).2]
  have h₁ := pow_le_pow_left₀ (sqrt_nonneg _) hl 4
  have h₂ := pow_le_pow_left₀ ((sqrt_nonneg _).trans hl) hu 4
  rw [he] at h₁
  rw [mul_pow,he] at h₂
  exact ⟨h₁,by convert h₂ using 1; dsimp [θ]; ring⟩

theorem torus_normal_heat_order {c : ℝ} (hc : 0 < c) {p : ℕ} {H : ℝ → ℝ}
    (h : HeatOrder H p 1) :
    HeatOrder (fun t => torusTrace c t * H t) (2+p) (shortTime c) := by
  obtain ⟨a,b,ha,hb,hH⟩ := h
  obtain ⟨u,v,hu,hv,hQ⟩ := torus_heat_order hc
  refine ⟨u*a,v*b,mul_pos hu ha,mul_pos hv hb,?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := hH t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  obtain ⟨h₃,h₄⟩ := hQ t ht
  have hpow : 0 < t ^ p := pow_pos ht.1 _
  have hlow := mul_le_mul h₃ h₁ (div_pos ha hpow).le ((div_pos hu (sq_pos_of_pos ht.1)).le.trans h₃)
  have hupp := mul_le_mul h₄ h₂ ((div_pos ha hpow).le.trans h₁) (div_pos hv (sq_pos_of_pos ht.1)).le
  simpa only [div_mul_div_comm,←pow_add] using And.intro hlow hupp

end UV.RadialSinglet
