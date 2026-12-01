import UV.ExchangeRadial
import UV.ExchangeVariance
import UV.ExchangeProbe

/-! The restricted positive four-hop comparison on a fixed cubic torus.
The time gaps have been rescaled by r⁸ and the three independent lifts
by √r. The comparison can be used before summing signed histories. -/
noncomputable section
namespace UV.ClosedReturn
open Real Set MeasureTheory ProbabilityTheory UV.SectorPlane
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Density in rescaled gap and displacement coordinates. The four visit
depths are sampled on the same path that supplies the radial ground waves. -/
def exchangeCrossedDensity (L κ : ℝ) (ℓ : ℤ) (marks moment : ℕ)
    (r T : ℝ) (y : ExchangeShape) (x : Spatial) (t : Fin 4→Icc (0:ℝ) T)
    (X N : ℝ→ℝ) (coulomb : ℝ) :=
  let u := fun i => X (t i)
  let Z := fun i => sqrt r • exchangeEdges y i
  let starts := fun i => x+sqrt r • exchangeStarts y i
  let heat := (sqrt r)^9 * ∏ i,twoBandDisplacementDensity (sqrt (κ*u i)) (Z i)
  let Y := exchangeHalfVariance (2*π/L) (L^3) starts Z u (fun i => t i) + coulomb
  r^24 * exchangeRadialFactor ℓ r T X N * heat * Y^moment *
    (exchangeProbeSum L (sqrt r) t u x y)^marks

/-- The complete lower density is uniform in the base, shape, short
dwells and Gaussian law. The additional Coulomb cost can be any
nonnegative term. No independence between the sampled depths is used. -/
theorem exchange_crossed_comparison {L κ : ℝ} (hL : 0<L) (hκ : 0<κ)
    (ℓ : ℤ) (marks moment : ℕ) :
    ∃ R>0, ∃ c>0, ∀ r∈Ioc (0:ℝ) R, ∀ T∈Ioc (0:ℝ) (6*r^8),
    ∀ y∈exchangeWindow, ∀ x∈exchangeBaseWindow L, ∀ t : Fin 4→Icc (0:ℝ) T,
    ∀ (P : Measure Ω) [IsProbabilityMeasure P] (W N : Ω→ℝ→ℝ) (K : Ω→ℝ),
    ExchangeGaussianWindow P W T → (∀ ω,Measurable (W ω)) → (∀ ω,Measurable (N ω)) →
    (∀ ω v,v∈Icc 0 T → |N ω v|≤2) → (∀ ω,0≤K ω) →
    ENNReal.ofReal (c*exchangeRadialWeight marks moment r) ≤ ∫⁻ ω in exchangeTube W T r,
      ENNReal.ofReal (exchangeCrossedDensity L κ ℓ marks moment r T y x t
        (fun v => r+W ω v) (N ω) (K ω)) ∂P := by
  let d := 2*π/L
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨R₁,h₁,cap,a,ha,ground⟩ := exchange_ground_window ℓ
  obtain ⟨R₂,h₂,b,hb,variance⟩ := exchange_variance_floor hd (pow_pos hL 3)
  obtain ⟨R₃,h₃,probe⟩ := exchange_probe_floor hL
  obtain ⟨h,hh,heat⟩ := exchange_heat_window hκ 6
  let C := a*h*b^moment*(d/4)^marks
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨min R₁ (min R₂ R₃),lt_min h₁ (lt_min h₂ h₃),C/2,half_pos hC,?_⟩
  intro r hr T hT y hy x hx t P prob W N K law mw mn pairs nonneg
  have r₁ := hr.2.trans (min_le_left ..)
  have r₂ := (hr.2.trans (min_le_right ..)).trans (min_le_left ..)
  have r₃ := (hr.2.trans (min_le_right ..)).trans (min_le_right ..)
  have small := r₁.trans cap
  have hs := sqrt_pos.mpr hr.1
  have hrpos := hr.1
  have hw : 0≤exchangeRadialWeight marks moment r := by unfold exchangeRadialWeight; positivity
  obtain ⟨meas,mass⟩ := exchange_tube_probability P W hr.1 small hT.1 hT.2 law
  have each (ω) (tube : ω∈exchangeTube W T r) :
      C*exchangeRadialWeight marks moment r ≤ exchangeCrossedDensity L κ ℓ marks moment r T y x t
        (fun v => r+W ω v) (N ω) (K ω) := by
    let u := fun i => r+W ω (t i)
    have budget : r^3≤r/2 := by
      have hsmall := pow_le_pow_left₀ hr.1.le small 2
      nlinarith only [mul_le_mul_of_nonneg_right hsmall hr.1.le,hr.1.le]
    have depths (i) : u i∈Icc (r/2) (2*r) := by
      have e := abs_le.mp (tube _ (t i).property)
      dsimp [u]; constructor <;> linarith [e.1,e.2,hr.1]
    have g := ground r ⟨hr.1,r₁⟩ T hT (fun v => r+W ω v) (N ω) (measurable_const.add (mw ω)) (mn ω) fun v hv =>
      ⟨by simpa only [add_sub_cancel_left] using tube v hv,pairs ω v hv⟩
    have v := variance r ⟨hr.1,r₂⟩ y hy x u (fun i => (t i:ℝ)) depths
    have p := probe r ⟨hr.1,r₃⟩ y hy x hx t u (fun i => ⟨(half_pos hr.1).le.trans (depths i).1,(depths i).2⟩)
    have z := heat hr.1 (fun i => u i/r) (exchangeEdges y) (fun i =>
      ⟨(le_div_iff₀ hr.1).mpr (by linarith [(depths i).1]),
       (div_le_iff₀ hr.1).mpr (by linarith [(depths i).2])⟩) (exchange_length_bound hy)
    have cancel (i) : r*(u i/r)=u i := by field_simp
    simp only [cancel] at z
    have v' := v.trans (le_add_of_nonneg_right (nonneg ω))
    have hrad : 0≤a*r^4 := by positivity
    have hheat : 0≤h/(sqrt r)^3 := by positivity
    have hv : 0≤b/sqrt r := by positivity
    have hp : 0≤(2*π/L)/4*r := by positivity
    have g' := mul_le_mul_of_nonneg_left g (show 0≤r^24 by positivity)
    have gz := mul_le_mul g' z hheat ((mul_nonneg (by positivity) hrad).trans g')
    have gv := mul_le_mul gz (pow_le_pow_left₀ hv v' moment) (pow_nonneg hv _)
      ((mul_nonneg (mul_nonneg (by positivity) hrad) hheat).trans gz)
    have all := mul_le_mul gv (pow_le_pow_left₀ hp p marks) (pow_nonneg hp _)
      ((mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hrad) hheat) (pow_nonneg hv _)).trans gv)
    apply le_trans _ all
    dsimp [C,exchangeRadialWeight,d]
    apply le_of_eq
    simp only [mul_pow,div_pow]
    ring
  have budget := ENNReal.ofReal_le_ofReal mass
  rw [ofReal_measureReal] at budget
  let w := exchangeRadialWeight marks moment r
  calc
    ENNReal.ofReal (C/2*w) = ENNReal.ofReal (C*w)*ENNReal.ofReal (1/2) := by
      rw [←ENNReal.ofReal_mul (mul_nonneg hC.le hw)]; congr 1; ring
    _ ≤ ENNReal.ofReal (C*w)*P (exchangeTube W T r) := mul_le_mul_left' budget _
    _ = ∫⁻ _ in exchangeTube W T r, ENNReal.ofReal (C*w) ∂P := by simp
    _ ≤ _ := setLIntegral_mono' meas fun ω hω => ENNReal.ofReal_le_ofReal (each ω hω)

/-- At the critical moment the restricted density contributes at least
c log(R/ε) with a radial cutoff ε. This works for extended densities,
including an infinite integral on a compact subinterval. -/
theorem exchange_density_log_cutoff {c ε R : ℝ} (hc : 0<c) (hε : 0<ε) (hR : ε≤R)
    (marks : ℕ) (F : ℝ→ℝ≥0∞)
    (lower : ∀ r∈Ioc (0:ℝ) R, ENNReal.ofReal (c*exchangeRadialWeight marks (55+2*marks) r)≤F r) :
    ENNReal.ofReal (c*log (R/ε)) ≤ ∫⁻ r in Ioc ε R,F r := by
  have positive (r) (hr : r∈uIcc ε R) : 0<r := hε.trans_le ((uIcc_of_le hR ▸ hr).1)
  have integrable : IntervalIntegrable (fun r : ℝ => c*r⁻¹) volume ε R :=
    (continuousOn_const.mul (continuousOn_id.inv₀ fun r hr => (positive r hr).ne')).intervalIntegrable
  have eqn : c*log (R/ε)=∫ r in Ioc ε R,c*r⁻¹ := by
    rw [←intervalIntegral.integral_of_le hR,intervalIntegral.integral_const_mul,integral_inv_of_pos hε (hε.trans_le hR)]
  rw [eqn,ofReal_integral_eq_lintegral_ofReal integrable.1]
  · apply setLIntegral_mono' measurableSet_Ioc
    intro r hr
    have pos := hε.trans hr.1
    have cost := lower r ⟨pos,hr.2⟩
    rw [exchange_radial_exponent pos] at cost
    push_cast at cost
    rwa [show 53/2+(marks:ℝ)-(55+2*(marks:ℝ))/2 = -1 by ring,Real.rpow_neg_one] at cost
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr => mul_nonneg hc.le (inv_nonneg.mpr (hε.trans hr.1).le)

/-- Removing the cutoff gives an infinite critical moment of the positive
comparison. There is no assumption that any lower moment exists. -/
theorem exchange_density_critical_infinite {c R : ℝ} (hc : 0<c) (hR : 0<R) (marks : ℕ) (F : ℝ→ℝ≥0∞)
    (lower : ∀ r∈Ioc (0:ℝ) R, ENNReal.ofReal (c*exchangeRadialWeight marks (55+2*marks) r)≤F r) :
    (∫⁻ r in Ioc 0 R,F r)=⊤ := by
  by_contra finite
  let M := (∫⁻ r in Ioc 0 R,F r).toReal
  let a := (M+1)/c
  have ha : 0<a := div_pos (by dsimp [M]; positivity) hc
  have he : 0<R/exp a := div_pos hR (exp_pos a)
  have small : R/exp a≤R := div_le_self hR.le (one_le_exp ha.le)
  have cut := exchange_density_log_cutoff hc he small marks F lower
  have upper := cut.trans (lintegral_mono_set (Ioc_subset_Ioc he.le le_rfl))
  have bound := (ENNReal.ofReal_le_iff_le_toReal finite).mp upper
  rw [show R/(R/exp a)=exp a by field_simp,log_exp] at bound
  change c*((M+1)/c)≤M at bound
  field_simp at bound
  linarith

/-- On each admissible rescaled gap schedule, integrating the positive
four-chord density over radii and confined paths gives an infinite moment.
The base and shape range over their full positive-volume open sets. -/
theorem exchange_crossed_critical {L κ : ℝ} (hL : 0<L) (hκ : 0<κ)
    (ℓ : ℤ) (marks : ℕ) :
    ∃ R₀>0, ∀ R∈Ioc (0:ℝ) R₀, ∀ y∈exchangeWindow, ∀ x∈exchangeBaseWindow L,
    ∀ (T : ℝ→ℝ) (t : ∀ r : ℝ, Fin 4→Icc (0:ℝ) (T r)),
    ∀ (P : Measure Ω) [IsProbabilityMeasure P] (W N : ℝ→Ω→ℝ→ℝ) (K : ℝ→Ω→ℝ),
    (∀ r∈Ioc (0:ℝ) R,T r∈Ioc (0:ℝ) (6*r^8)) →
    (∀ r∈Ioc (0:ℝ) R,ExchangeGaussianWindow P (W r) (T r)) →
    (∀ r ω,Measurable (W r ω)) → (∀ r ω,Measurable (N r ω)) →
    (∀ r ω v,v∈Icc 0 (T r) → |N r ω v|≤2) → (∀ r ω,0≤K r ω) →
    (∫⁻ r in Ioc 0 R, ∫⁻ ω in exchangeTube (W r) (T r) r,
      ENNReal.ofReal (exchangeCrossedDensity L κ ℓ marks (55+2*marks) r (T r) y x (t r)
        (fun v => r+W r ω v) (N r ω) (K r ω)) ∂P)=⊤ := by
  obtain ⟨R₀,h₀,c,hc,lower⟩ := exchange_crossed_comparison (Ω:=Ω) hL hκ ℓ marks (55+2*marks)
  refine ⟨R₀,h₀,?_⟩
  intro R hR y hy x hx T t P prob W N K time law mw mn pairs nonneg
  apply exchange_density_critical_infinite hc hR.1 marks
  intro r hr
  exact lower r ⟨hr.1,hr.2.trans hR.2⟩ (T r) (time r hr) y hy x hx (t r) P (W r) (N r)
    (K r) (law r hr) (mw r) (mn r) (pairs r) (nonneg r)

end UV.ClosedReturn
