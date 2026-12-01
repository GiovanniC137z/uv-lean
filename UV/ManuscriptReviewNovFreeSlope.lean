import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The geometric tip of the free-outer-slope quadrature appearing in
`cor:geo-free-slope-uv`. Using the tip parameter `t = 1 / √w` makes both
integrands continuous at zero. The physical radial coordinate is `depth C t`. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology

namespace UV.FreeSlopeTip

/-- The regular part of the first integral `g² = w³/3 + C`. -/
def speed (C t : ℝ) := √(1 / 3 + C * t ^ 6)

/-- Proper radius as a function of the tip parameter. -/
def depth (C t : ℝ) := ∫ u in (0 : ℝ)..t, 2 / speed C u

/-- The integral of `g⁻² dr` in the tip coordinate. -/
def profileIntegral (C t : ℝ) := ∫ u in (0 : ℝ)..t, u ^ 6 * (2 / (speed C u) ^ 3)

/-- The solution with the normalization `c = 3√C` from the free-slope
boundary condition, expressed at proper radius `depth C t`. -/
def profile (C t : ℝ) := 3 * √C * (speed C t / t ^ 3) * profileIntegral C t

private theorem speed_pos {C : ℝ} (hC : 0 ≤ C) (t : ℝ) : 0 < speed C t := by
  apply Real.sqrt_pos.mpr
  positivity

private theorem speed_continuous (C : ℝ) : Continuous (speed C) := by
  unfold speed
  fun_prop

/-- In the tip coordinate the unscaled first integral is exactly the
manuscript's `g = √(w³/3+C)` at `w = 1/t²`. -/
theorem speed_in_quadrature (C t : ℝ) (ht : 0 < t) :
    √((1 / t ^ 2) ^ 3 / 3 + C) = speed C t / t ^ 3 := by
  calc
    _ = √((1 / 3 + C * t ^ 6) / (t ^ 3) ^ 2) := by
      congr 1
      field_simp
    _ = _ := by rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]; rfl

/-- Change variables in both of the original quadratures at once.
For `n = 0` this is the depth integral, and `n = 1` gives the primitive
in the circumference profile. The finite cutoffs avoid any endpoint
assumption at the singular tip. -/
theorem quadrature_change {C s t : ℝ} (hC : 0 < C) (hs : 0 < s)
    (hst : s ≤ t) (n : ℕ) :
    (∫ w in (1 / t ^ 2)..(1 / s ^ 2), 1 / √(w ^ 3 / 3 + C) ^ (2 * n + 1)) =
    ∫ u in s..t, u ^ (6 * n) * (2 / speed C u ^ (2 * n + 1)) := by
  let W := fun u : ℝ => 1 / u ^ 2
  let D := fun u : ℝ => -2 / u ^ 3
  let F := fun w : ℝ => 1 / √(w ^ 3 / 3 + C) ^ (2 * n + 1)
  have hu {u : ℝ} (h : u ∈ uIcc s t) : 0 < u := hs.trans_le ((uIcc_of_le hst ▸ h).1)
  have d (u : ℝ) (h : u ∈ uIcc s t) : HasDerivAt W (D u) u := by
    have hpos := hu h
    convert (hasDerivAt_pow 2 u).inv (pow_ne_zero _ hpos.ne') using 1
    · ext x
      simp [W, one_div]
    · dsimp [D]
      field_simp
  have hd : ContinuousOn D (uIcc s t) := by
    apply continuousOn_const.div (continuous_id.pow 3).continuousOn
    exact fun u h => pow_ne_zero _ (hu h).ne'
  have hf : ContinuousOn F (W '' uIcc s t) := by
    apply continuousOn_const.div
    · exact ((Real.continuous_sqrt.comp ((continuous_id.pow 3).div_const 3 |>.add continuous_const)).pow _).continuousOn
    · rintro _ ⟨u, h, rfl⟩
      exact pow_ne_zero _ (Real.sqrt_pos.mpr (by dsimp [W]; positivity)).ne'
  have eq := intervalIntegral.integral_comp_mul_deriv' d hd hf
  change (∫ w in W t..W s, F w) = _
  rw [intervalIntegral.integral_symm, ← eq, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u h
  have hpos := hu h
  dsimp [W, F, D]
  rw [speed_in_quadrature C u hpos, div_pow]
  have hp : (u ^ 3) ^ (2 * n + 1) = u ^ (6 * n) * u ^ 3 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hp]
  field_simp [(speed_pos hC.le u).ne', hpos.ne']

/-- The two normalized primitives differ by an explicit boundary term.
At the outer endpoint it tends to zero. -/
theorem normalization_identity {C : ℝ} (hC : 0 < C) (t : ℝ) :
    depth C t - 3 * C * profileIntegral C t = 2 * t / speed C t := by
  have hs := speed_continuous C
  have h₁ : Continuous (fun u : ℝ => 2 / speed C u) :=
    continuous_const.div hs (fun u => (speed_pos hC.le u).ne')
  have h₂ : Continuous (fun u : ℝ => u ^ 6 * (2 / speed C u ^ 3)) :=
    (continuous_id.pow 6).mul (continuous_const.div (hs.pow 3)
      (fun u => pow_ne_zero _ (speed_pos hC.le u).ne'))
  let deriv := fun u : ℝ => 2 / speed C u - 3 * C * (u ^ 6 * (2 / speed C u ^ 3))
  have d (u : ℝ) : HasDerivAt (fun x => 2 * x / speed C x) (deriv u) u := by
    have hpos := speed_pos hC.le u
    have dp : HasDerivAt (fun x : ℝ => 1 / 3 + C * x ^ 6) (C * (6 * u ^ 5)) u := by
      simpa using (((hasDerivAt_pow 6 u).const_mul C).const_add (1/3))
    have ds := dp.sqrt (show (1:ℝ) / 3 + C * u ^ 6 ≠ 0 by positivity)
    change HasDerivAt (speed C) _ u at ds
    convert ((hasDerivAt_id u).const_mul 2).div ds hpos.ne' using 1
    dsimp [deriv]
    rw [show √(1 / 3 + C * u ^ 6) = speed C u from rfl]
    field_simp [hpos.ne']
    ring
  rw [depth, profileIntegral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) ((continuous_const.mul h₂).intervalIntegrable _ _)]
  change (∫ u in (0 : ℝ)..t, deriv u) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    ((h₁.sub (continuous_const.mul h₂)).intervalIntegrable _ _)]
  simp

/-- Unit total proper length fixes the other complete quadrature and hence
the multiplier in the normalized circumference profile. -/
theorem outer_normalization {C : ℝ} (hC : 0 < C)
    (hlength : Tendsto (depth C) atTop (𝓝 1)) :
    Tendsto (profileIntegral C) atTop (𝓝 (1 / (3 * C))) ∧
      (∀ c : ℝ, c * √C * (1 / (3 * C)) = 1 → c = 3 * √C) := by
  have hsq := Real.sq_sqrt hC.le
  have hrem : Tendsto (fun t : ℝ => 2 * t / speed C t) atTop (𝓝 0) := by
    have hbound : Tendsto (fun t : ℝ => (2 / √C) / t ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact div_nonneg (by positivity) (speed_pos hC.le t).le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      have hs := speed_pos hC.le t
      have hsquare : speed C t ^ 2 = 1 / 3 + C * t ^ 6 := Real.sq_sqrt (by positivity)
      have hslo : √C * t ^ 3 ≤ speed C t := by
        apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) hs.le
        rw [mul_pow, hsq, ← pow_mul, hsquare]
        norm_num
      apply (div_le_iff₀ hs).mpr
      calc 2 * t = (2 / √C / t ^ 2) * (√C * t ^ 3) := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left hslo (by positivity)
  constructor
  · have lim := (hlength.sub hrem).div_const (3 * C)
    rw [sub_zero] at lim
    apply lim.congr (fun t => ?_)
    dsimp
    rw [← normalization_identity hC t]
    field_simp
    ring
  · intro c hc
    field_simp at hc
    have hn := Real.sqrt_pos.mpr hC
    apply (mul_left_inj' hn.ne').mp
    nlinarith

private theorem integral_monomial_tip (u : ℝ → ℝ) (hu : Continuous u) (n : ℕ) :
    Tendsto (fun t : ℝ => (∫ x in 0..t, x ^ n * u x) / t ^ (n + 1))
      (𝓝[>] 0) (𝓝 (u 0 / (n + 1))) := by
  let f := fun t : ℝ => ∫ x in 0..t, x ^ n * u x
  have hcont : Continuous (fun x : ℝ => x ^ n * u x) := by fun_prop
  have hf (x : ℝ) : HasDerivAt f (x ^ n * u x) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hg (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ (n+1)) (((n:ℝ)+1) * x ^ n) x := by
    simpa using hasDerivAt_pow (n+1) x
  have ht : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  apply HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall hf) (Eventually.of_forall hg)
    (ht.mono (fun x hx => by positivity))
  · simpa [f] using (hf 0).continuousAt.continuousWithinAt.tendsto (s := Ioi 0)
  · simpa using (hg 0).continuousAt.continuousWithinAt.tendsto (s := Ioi 0)
  · apply ((hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div_const ((n:ℝ)+1)).congr'
    filter_upwards [ht] with x hx
    field_simp

/-- The physical depth has a simple zero and the norm of the slope has
the correct cubic tip singularity. -/
theorem depth_speed_tip {C : ℝ} (hC : 0 < C) :
    Tendsto (fun t => depth C t / t) (𝓝[>] 0) (𝓝 (2 / speed C 0)) ∧
    Tendsto (fun t => depth C t ^ 3 * (speed C t / t ^ 3)) (𝓝[>] 0) (𝓝 24) := by
  have hs := speed_continuous C
  have h : Tendsto (fun t => depth C t / t) (𝓝[>] 0) (𝓝 (2 / speed C 0)) := by
    simpa [depth] using integral_monomial_tip (fun t => 2 / speed C t)
      (continuous_const.div hs (fun t => (speed_pos hC.le t).ne')) 0
  refine ⟨h, ?_⟩
  have hzero := speed_pos hC.le 0
  have hsq : speed C 0 ^ 2 = 1 / 3 := by norm_num [speed, Real.sq_sqrt]
  convert (h.pow 3).mul (hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) using 1
  · ext t
    ring
  · field_simp
    rw [hsq]
    norm_num

/-- The coefficient of the quartic profile is `√C/56` in proper radial
distance. This limit derives the leading constant from the quadrature. -/
theorem quartic_profile_tip {C : ℝ} (hC : 0 < C) :
    Tendsto (fun t => profile C t / depth C t ^ 4) (𝓝[>] 0) (𝓝 (√C / 56)) := by
  have hs := speed_continuous C
  have hI : Tendsto (fun t => profileIntegral C t / t ^ 7) (𝓝[>] 0)
      (𝓝 ((2 / speed C 0 ^ 3) / 7)) := by
    simpa [profileIntegral, show (6 : ℝ) + 1 = 7 by norm_num] using integral_monomial_tip (fun t => 2 / speed C t ^ 3)
      (continuous_const.div (hs.pow 3) (fun t => pow_ne_zero _ (speed_pos hC.le t).ne')) 6
  have hR := (depth_speed_tip hC).1
  have h0 := speed_pos hC.le 0
  have hsq : speed C 0 ^ 2 = 1 / 3 := by norm_num [speed, Real.sq_sqrt]
  have hS : Tendsto (speed C) (𝓝[>] 0) (𝓝 (speed C 0)) :=
    hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := ((hS.const_mul (3 * √C)).mul hI).div (hR.pow 4) (by positivity)
  have hvalue : ((3 * √C * speed C 0) * (2 / speed C 0 ^ 3 / 7)) / (2 / speed C 0) ^ 4 = √C / 56 := by
    field_simp
    rw [hsq]
    norm_num
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
  dsimp [profile]
  rw [div_pow]
  field_simp

/-- The quartic limit in the proper radius `r` for any circumference
profile represented by the free-slope quadrature. The range of the depth
map contains a full right neighborhood of the tip. -/
theorem proper_radius_quartic_tip {C : ℝ} (hC : 0 < C)
    (f : ℝ → ℝ) (hf : ∀ t > 0, f (depth C t) = profile C t) :
    Tendsto (fun r => f r / r ^ 4) (𝓝[>] 0) (𝓝 (√C / 56)) := by
  have hi : Continuous (fun u => 2 / speed C u) :=
    continuous_const.div (speed_continuous C) (fun u => (speed_pos hC.le u).ne')
  have hD : Continuous (depth C) := (intervalIntegral.differentiable_integral_of_continuous hi).continuous
  apply tendsto_def.mpr
  intro S hS
  obtain ⟨t, ht, hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (quartic_profile_tip hC hS)
  have hpos (u : ℝ) : 0 < 2 / speed C u := div_pos zero_lt_two (speed_pos hC.le u)
  have hDt : 0 < depth C t := intervalIntegral.integral_pos ht hi.continuousOn
    (fun x _ => (hpos x).le) ⟨0, ⟨le_rfl, ht.le⟩, hpos 0⟩
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨depth C t, hDt, ?_⟩
  intro r hr
  have h0 : depth C 0 = 0 := by simp [depth]
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo ht.le hD.continuousOn
    (show r ∈ Ioo (depth C 0) (depth C t) by simpa only [h0] using hr)
  simpa only [Set.mem_preimage, hf u hu.1] using hnear hu

/-- Ground-state comparison function on a rotational surface. The primitive
`A` has derivative `1/f`, and `B` has derivative `f` in proper radius. -/
def barrier (f A B : ℝ → ℝ) (q b r : ℝ) :=
  exp (log (f r) / 2 + q * A r - b * B r)

theorem barrier_value {f A B : ℝ → ℝ} {q b r : ℝ} (hf : 0 < f r) :
    barrier f A B q b r = √(f r) * exp (q * A r - b * B r) := by
  rw [barrier, add_sub_assoc, exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hf]
  ring_nf

private def logSlope (f df : ℝ → ℝ) (q b r : ℝ) :=
  (df r / 2 + q) / f r - b * f r

private theorem barrier_derivative {f df A B : ℝ → ℝ} {q b r : ℝ} (hf : 0 < f r)
    (hd : HasDerivAt f (df r) r) (hA : HasDerivAt A (1 / f r) r)
    (hB : HasDerivAt B (f r) r) :
    HasDerivAt (barrier f A B q b) (logSlope f df q b r * barrier f A B q b r) r := by
  convert ((((hd.log hf.ne').div_const 2).add (hA.const_mul q)).sub (hB.const_mul b)).exp using 1
  unfold logSlope barrier
  simp only [Pi.sub_apply, Pi.add_apply]
  field_simp [hf.ne']

/-- The Schrödinger potential `(√f)″/√f + q²/f²` and the comparison
residual `2bq − E + 2bf′ − b²f²` on the actual variable profile.
The pointwise differential identity applies without replacing the
minimizing circumference by the exact power law. -/
theorem barrier_radial_residual {f df A B : ℝ → ℝ} {q b E r ddf : ℝ}
    (hf : 0 < f r) (hd : HasDerivAt f (df r) r) (hdd : HasDerivAt df ddf r)
    (hA : HasDerivAt A (1 / f r) r) (hB : HasDerivAt B (f r) r) :
    HasDerivAt (fun x => ((df x / 2 + q) / f x - b * f x) * barrier f A B q b x)
      ((ddf / (2 * f r) - (df r) ^ 2 / (4 * (f r) ^ 2) + q ^ 2 / (f r) ^ 2 - E
          - (2 * b * q - E + 2 * b * df r - b ^ 2 * (f r) ^ 2)) * barrier f A B q b r) r := by
  have ds := ((((hdd.div_const 2).add_const q).div hd hf.ne').sub (hd.const_mul b))
  convert ds.mul (barrier_derivative hf hd hA hB (q := q) (b := b)) using 1
  unfold logSlope
  simp only [Pi.sub_apply, Pi.div_apply]
  field_simp [hf.ne']
  ring

end UV.FreeSlopeTip
