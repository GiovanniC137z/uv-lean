import UV.ContinueSpectrumGreen
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Inversion of the positive normal action in each Euclidean momentum
channel. Its completed coordinates are the boundary trace and U′+κU.
The layer readout in these coordinates determines its Green form. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.RevisionSpectrum

/-- The normal-coordinate kernel taking the first-order forcing at s to
the field at depth r, with a fixed boundary trace. -/
def bulkTracePulse (κ r : ℝ) : ℝ → ℝ :=
  (Ioc 0 r).indicator (fun s => Real.exp (κ*(s-r)))

/-- The inverse of the diagonal quadratic energy in its boundary and
Dirichlet coordinates, paired against two evaluation functionals. -/
def bulkTraceGram (β d κ r r' : ℝ) : ℝ :=
  Real.exp (-κ*r) * Real.exp (-κ*r') / d +
    (∫ s : ℝ,bulkTracePulse κ r s * bulkTracePulse κ r' s) / β

/-- Polarization of the action in the manuscript. The integrated cross
term is exactly the boundary trace contribution βκ u(0)v(0). -/
theorem positive_bulk_action_square (B β κ : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hsu : HasCompactSupport u) :
    B*u 0*v 0 + β*∫ t in Ioi (0:ℝ), deriv u t*deriv v t + κ^2*u t*v t =
    (B+β*κ)*u 0*v 0 + β*∫ t in Ioi (0:ℝ), (deriv u t + κ*u t)*(deriv v t + κ*v t) := by
  have ht := (hsu.mul_right (f' := v)).integral_Ioi_deriv_eq (hu.mul hv) 0
  have hc : Continuous (fun t => deriv u t*deriv v t + κ^2*u t*v t) :=
    ((hu.continuous_deriv le_rfl).mul (hv.continuous_deriv le_rfl)).add
      ((continuous_const.mul hu.continuous).mul hv.continuous)
  have hcs : HasCompactSupport (fun t => deriv u t*deriv v t + κ^2*u t*v t) :=
    (hsu.deriv.mul_right (f' := deriv v)).add ((hsu.mul_left (f := fun _ => κ^2)).mul_right (f' := v))
  have hi := (hc.integrable_of_hasCompactSupport hcs (μ := volume)).integrableOn (s := Ioi (0:ℝ))
  have hdi : IntegrableOn (deriv (u*v)) (Ioi 0) :=
    ((hu.mul hv).continuous_deriv le_rfl).integrable_of_hasCompactSupport (hsu.mul_right.deriv) |>.integrableOn
  have he : (∫ t in Ioi (0:ℝ), (deriv u t + κ*u t)*(deriv v t + κ*v t)) =
      (∫ t in Ioi (0:ℝ), deriv u t*deriv v t + κ^2*u t*v t) +
        κ*∫ t in Ioi (0:ℝ), deriv (u*v) t := by
    rw [← integral_const_mul,← integral_add hi (hdi.const_mul _)]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    dsimp only
    rw [deriv_mul ((hu.differentiable le_rfl) t) ((hv.differentiable le_rfl) t)]
    ring
  change (∫ t in Ioi (0:ℝ), deriv (u*v) t) = -(u 0*v 0) at ht
  rw [he,ht]
  ring

private theorem bulkTracePulse_test (κ r : ℝ) (hr : 0≤r) (g : ℝ → ℝ) :
    (∫ s : ℝ, bulkTracePulse κ r s*g s) = ∫ s in (0:ℝ)..r, Real.exp (κ*(s-r))*g s := by
  rw [intervalIntegral.integral_of_le hr, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  by_cases hs : s ∈ Ioc 0 r <;> simp [bulkTracePulse,hs]

/-- The half-line field at r is recovered from the two completed action
coordinates. Equivalently this is its weak Riesz identity for the explicit
inverse vector with coordinates exp(−κr)/d and pulse(r)/β. -/
theorem positive_bulk_trace_riesz {β d : ℝ} (hβ : 0<β) (hd : 0<d) (κ : ℝ)
    {r : ℝ} (hr : 0≤r) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    d * (Real.exp (-κ*r)/d) * u 0 +
      β * ∫ s : ℝ, (bulkTracePulse κ r s/β) * (deriv u s + κ*u s) = u r := by
  have hex (s : ℝ) : HasDerivAt (fun t => Real.exp (κ*(t-r)))
      (Real.exp (κ*(s-r))*κ) s := by
    simpa using (((hasDerivAt_id s).sub_const r).const_mul κ).exp
  let F := fun t => Real.exp (κ*(t-r))*u t
  have hF (s : ℝ) : HasDerivAt F (Real.exp (κ*(s-r))*(deriv u s + κ*u s)) s := by
    convert (hex s).mul (((hu.differentiable le_rfl) s).hasDerivAt) using 1
    ring
  have hc : Continuous (fun s => Real.exp (κ*(s-r))*(deriv u s + κ*u s)) :=
    (by fun_prop : Continuous (fun s : ℝ => Real.exp (κ*(s-r)))).mul
      ((hu.continuous_deriv le_rfl).add (continuous_const.mul hu.continuous))
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
    (fun t _ => hF t) (hc.intervalIntegrable _ _)
  have he : (∫ s : ℝ, (bulkTracePulse κ r s/β) * (deriv u s + κ*u s)) =
      (∫ s : ℝ, bulkTracePulse κ r s * (deriv u s + κ*u s)) / β := by
    rw [←integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by dsimp only; ring
  rw [he,bulkTracePulse_test κ r hr,ht]
  simp [F,←neg_mul]
  field_simp
  ring

private theorem bulkTracePulse_overlap (κ : ℝ) {r r' : ℝ} (hr : 0≤r) (hr' : 0≤r') :
    (∫ s : ℝ, bulkTracePulse κ r s * bulkTracePulse κ r' s) =
      ∫ s in (0:ℝ)..min r r', Real.exp (κ*(2*s-r-r')) := by
  rw [intervalIntegral.integral_of_le (le_min hr hr'), ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  by_cases h₁ : s∈Ioc 0 r <;> by_cases h₂ : s∈Ioc 0 r'
  · have hm : s∈Ioc 0 (min r r') := ⟨h₁.1,le_min h₁.2 h₂.2⟩
    simp only [bulkTracePulse,indicator_of_mem h₁,indicator_of_mem h₂,indicator_of_mem hm, ← Real.exp_add]
    congr 1
    ring
  all_goals
    have hm : s ∉ Ioc 0 (min r r') := by
      rintro ⟨hp,hle⟩
      first | exact h₂ ⟨hp,(le_min_iff.mp hle).2⟩ | exact h₁ ⟨hp,(le_min_iff.mp hle).1⟩
    simp [bulkTracePulse,h₁,h₂,hm]

/-- Exact integral of the two Dirichlet innovation pulses at arbitrary
nonnegative sampled depths. -/
theorem positive_bulk_dirichlet_overlap {κ r r' : ℝ} (hκ : 0<κ) (hr : 0≤r) (hr' : 0≤r') :
    (∫ s : ℝ,bulkTracePulse κ r s * bulkTracePulse κ r' s) =
      (Real.exp (-|r-r'| * κ) - Real.exp (-(r+r')*κ))/(2*κ) := by
  rw [bulkTracePulse_overlap κ hr hr']
  have hd (s : ℝ) : HasDerivAt (fun t => Real.exp (κ*(2*t-r-r')) / (2*κ))
      (Real.exp (κ*(2*s-r-r'))) s := by
    convert (((((((hasDerivAt_id s).const_mul 2).sub_const r).sub_const r').const_mul κ).exp).div_const (2*κ))
      using 1
    simp only [id_eq]
    field_simp
  have hc : Continuous (fun t : ℝ => Real.exp (κ*(2*t-r-r'))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  have he : κ*(2*min r r'-r-r') = -|r-r'| * κ := by
    rcases le_total r r' with h | h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [he,show κ*(2*0-r-r') = -(r+r')*κ by ring]
  ring

/-- The boundary/layer Green blocks as inverse action forms in an arbitrary
nonnegative momentum channel with a decaying normal mode. No spectral gap
between the two masses is required. -/
theorem positive_bulk_green_blocks {β b M₂ x : ℝ} (hβ : 0<β) (hb : 0≤b) (hx : 0≤x)
    (hm : 0<x+M₂) {r r' : ℝ} (hr : 0≤r) (hr' : 0≤r') :
    let κ := Real.sqrt (x+M₂)
    let d := x+b+β*κ
    bulkTraceGram β d κ 0 0 = d⁻¹ ∧
      bulkTraceGram β d κ 0 r = Real.exp (-r*κ)/d ∧
      bulkTraceGram β d κ r r' = continueBulkLayerGreen β b M₂ x r r' ∧
      (∀ {u : ℝ → ℝ}, ContDiff ℝ 1 u →
        d * (Real.exp (-κ*r)/d)*u 0 +
          β*(∫ s : ℝ, (bulkTracePulse κ r s/β)*(deriv u s + κ*u s)) = u r) := by
  dsimp only
  have hκ := Real.sqrt_pos.mpr hm
  have hd : 0 < x+b+β*Real.sqrt (x+M₂) := by positivity
  refine ⟨?_,?_,?_,fun hu => positive_bulk_trace_riesz hβ hd _ hr hu⟩
  · simp [bulkTraceGram,bulkTracePulse]
  · simp [bulkTraceGram,bulkTracePulse,mul_comm]
  · rw [bulkTraceGram,positive_bulk_dirichlet_overlap hκ hr hr',continueBulkLayerGreen,←Real.exp_add]
    rw [show -Real.sqrt (x+M₂)*r + -Real.sqrt (x+M₂)*r' = -(r+r')*Real.sqrt (x+M₂) by ring]
    ring

/-- The closed-form Green column itself realizes the two inverse energy
coordinates, including the discontinuity in its derivative at the source
layer. The derivative is needed only off that single depth. -/
theorem positive_bulk_green_coordinates {β b M₂ x y : ℝ} (hβ : 0<β) (hm : 0<x+M₂) (hy : 0≤y) :
    let κ := Real.sqrt (x+M₂)
    let d := x+b+β*κ
    let G := fun t => continueBulkLayerGreen β b M₂ x t y
    G 0 = Real.exp (-κ*y)/d ∧ ∀ t > 0, t ≠ y →
      deriv G t + κ*G t = bulkTracePulse κ y t/β := by
  intro κ d G
  have hk : 0<κ := Real.sqrt_pos.mpr hm
  constructor
  · simp [G,continueBulkLayerGreen,κ,d,abs_of_nonneg hy,mul_comm]
  intro t ht hty
  have h₁ (t : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (-(z+y)*κ))
      (Real.exp (-(t+y)*κ)*(-κ)) t := by
    simpa using ((((hasDerivAt_id t).add_const y).neg.mul_const κ).exp)
  let c := (2*β*κ)⁻¹
  let L (rate z : ℝ) := Real.exp (rate*(z-y)) * c + Real.exp (-(z+y)*κ) * (d⁻¹-c)
  have hL (rate : ℝ) : HasDerivAt (L rate)
      (Real.exp (rate*(t-y))*rate*c + Real.exp (-(t+y)*κ)*(-κ)*(d⁻¹-c)) t := by
    have h₂ : HasDerivAt (fun z => Real.exp (rate*(z-y))) (Real.exp (rate*(t-y))*rate) t := by
      simpa using (((hasDerivAt_id t).sub_const y).const_mul rate).exp
    exact (h₂.mul_const c).add ((h₁ t).mul_const _)
  rcases lt_or_gt_of_ne hty with h | h
  · have he : G =ᶠ[𝓝 t] L κ := by
      filter_upwards [gt_mem_nhds h] with z hz
      dsimp [G,L,continueBulkLayerGreen,c,d,κ]
      rw [abs_of_neg (sub_neg.mpr hz)]
      ring_nf
    rw [he.deriv_eq,(hL κ).deriv,he.self_of_nhds]
    have hmem : t∈Ioc 0 y := ⟨ht,h.le⟩
    simp only [bulkTracePulse,indicator_of_mem hmem,L]
    dsimp [c]
    field_simp
    ring
  · have he : G =ᶠ[𝓝 t] L (-κ) := by
      filter_upwards [lt_mem_nhds h] with z hz
      dsimp [G,L,continueBulkLayerGreen,c,d,κ]
      rw [abs_of_pos (sub_pos.mpr hz)]
      ring_nf
    rw [he.deriv_eq,(hL (-κ)).deriv,he.self_of_nhds]
    have hmem : t∉Ioc 0 y := fun h' => h.not_ge h'.2
    simp only [bulkTracePulse,indicator_of_notMem hmem,zero_div,L]
    ring

/-- The actual Green column represents point evaluation in the
square-completed normal action. The point t=y can be removed in the bulk
energy integral with Lebesgue normal depth. -/
theorem positive_bulk_green_weak {β b M₂ x y : ℝ} (hβ : 0<β) (hb : 0≤b) (hx : 0≤x)
    (hm : 0<x+M₂) (hy : 0≤y) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    let κ := Real.sqrt (x+M₂)
    let d := x+b+β*κ
    let G := fun t => continueBulkLayerGreen β b M₂ x t y
    d * G 0 * u 0 +
      β*∫ t in Ioi (0:ℝ), (deriv G t + κ*G t)*(deriv u t + κ*u t) = u y := by
  intro κ d G
  have hk : 0<κ := Real.sqrt_pos.mpr hm
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨hz,hc⟩ := positive_bulk_green_coordinates hβ (b:=b) hm hy
  rw [show G 0 = _ from hz]
  have hri := positive_bulk_trace_riesz hβ hd κ hy hu
  rw [← hri]
  congr 2
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=volume) (f:=fun t => (bulkTracePulse κ y t/β)*(deriv u t+κ*u t)) (s:=Ioi (0:ℝ)) (fun t ht => by
    have hn : t ∉ Ioc 0 y := fun h => ht h.1
    simp [bulkTracePulse,hn])]
  apply integral_congr_ae
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ y := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi,(ae_mono Measure.restrict_le_self) hn] with t ht hty
  rw [show deriv G t + κ*G t = _ from hc t ht hty]

/-- At zero normal frequency the two innovation pulses are indicators of
depth intervals. Their Gram matrix supplies the removable endpoint of the
image formula directly from the anchored gradient energy. -/
theorem positive_bulk_zero_normal_blocks {β b r r' : ℝ} (hβ : 0<β) (hb : 0<b)
    (hr : 0≤r) (hr' : 0≤r') :
    bulkTraceGram β b 0 r r' = b⁻¹ + min r r'/β ∧
    ∀ {u : ℝ → ℝ}, ContDiff ℝ 1 u →
      b*b⁻¹*u 0 + β * (∫ s, (bulkTracePulse 0 r s/β)*deriv u s) = u r := by
  constructor
  · rw [bulkTraceGram,bulkTracePulse_overlap 0 hr hr']
    simp
  · intro u hu
    simpa using positive_bulk_trace_riesz hβ hb 0 hr hu

/-- When the zero-frequency boundary stiffness also vanishes, evaluation
at the boundary is unbounded in the remaining gradient action, even on
smooth, square-integrable, decaying trial fields with finite energy. -/
theorem positive_bulk_zero_stiffness_unbounded {β : ℝ} (hβ : 0<β) :
    ¬∃ C : ℝ, 0≤C ∧ ∀ u : ℝ → ℝ, ContDiff ℝ 1 u →
      IntegrableOn (fun t => (u t)^2) (Ioi 0) →
      IntegrableOn (fun t => (deriv u t)^2) (Ioi 0) →
      (u 0)^2 ≤ C*(β*∫ t in Ioi (0:ℝ), (deriv u t)^2) := by
  rintro ⟨C,hC,hbound⟩
  let a := (1+C*β)⁻¹
  have ha : 0<a := by dsimp [a]; positivity
  let u (t : ℝ) := Real.exp (-a*t)
  have hu : ContDiff ℝ 1 u := by dsimp [u]; fun_prop
  have hd (t : ℝ) : deriv u t = u t * (-a) := by
    simpa [u] using (((hasDerivAt_id t).const_mul (-a)).exp).deriv
  have he (t : ℝ) : (u t)^2 = Real.exp ((-(2*a))*t) := by
    dsimp [u]
    rw [sq,←Real.exp_add]
    congr 1
    ring
  have hneg : -(2*a)<0 := by linarith
  have hi : IntegrableOn (fun t => (u t)^2) (Ioi 0) := by
    simp_rw [he]
    exact integrableOn_exp_mul_Ioi hneg 0
  have hg (t : ℝ) : (deriv u t)^2 = a^2*Real.exp ((-(2*a))*t) := by rw [hd,mul_pow,he,neg_sq,mul_comm]
  have hgi : IntegrableOn (fun t => (deriv u t)^2) (Ioi 0) := by
    simp_rw [hg]
    exact (integrableOn_exp_mul_Ioi hneg 0).const_mul _
  have hE : (∫ t in Ioi (0:ℝ), (deriv u t)^2) = a/2 := by
    simp_rw [hg]
    rw [integral_const_mul, integral_exp_mul_Ioi hneg]
    simp only [mul_zero,Real.exp_zero]
    field_simp
  have bad := hbound u hu hi hgi
  rw [hE,show u 0=1 by simp [u],one_pow] at bad
  have htr : C*β*a<1 := by
    change C*β*(1+C*β)⁻¹<1
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  nlinarith

end UV.RevisionSpectrum
