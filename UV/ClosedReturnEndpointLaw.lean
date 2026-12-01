import UV.ClosedReturnKilledHeat

/-! Lower density of the selected two-hop term in radial coordinates. -/
noncomputable section
namespace UV.ClosedReturn
open Real MeasureTheory Set Filter UV.SeamResummed UV.NeutralTipCharge UV.OpticalCurrentCone UV.SectorPlane
open scoped Topology

/-- The positive two-endpoint density relative to dr du, spatial volume in
the rescaled displacement, and angular measures. The ground transform uses
one ground wavefunction at each end. -/
def endpointWeight (κ m E τ r u kernel : ℝ) (y : Spatial) : ℝ :=
  r^4 * neutralProfile r * (u^4 * neutralProfile u) * kernel *
    exp ((E-2*m)*τ) * ((sqrt r)^3 * twoBandDisplacementDensity (sqrt (κ*r)) (sqrt r • y) *
      twoBandDisplacementDensity (sqrt (κ*u)) (-(sqrt r • y)))

/-- A positive late radial band and an early interval reaching the tip can
be chosen for every sufficiently small positive heat scale. The constant is
uniform over the two spatial directions, time window and boundary exit law. -/
theorem endpoint_window_lower {Ω : Type*} [MeasurableSpace Ω] {κ a : ℝ}
    (hk : 0<κ) (ha : 0<a) (cap : a≤1/16) (M m E T : ℝ) :
    ∃ δ > 0, δ ≤ a/2 ∧ ∃ c > 0,
    ∀ r ∈ Ioo 0 δ, ∀ u ∈ Icc (δ/2) δ, ∀ y : Spatial, ‖y‖≤M →
    ∀ τ ∈ Icc 0 T, 2*sqrt τ ∈ Icc a (2*a) →
    ∀ x z : FiveSpace, ‖x‖=r → ‖z‖=u →
    ∀ exit : Measure Ω, exit univ ≤ 1 → ∀ scale : Ω → ℝ, ∀ loc : Ω → FiveSpace,
      Measurable scale → Measurable loc → (∀ᵐ ω ∂exit, 0<scale ω ∧ ‖loc ω‖=1) →
      c*(r^4*neutralChargeDensity r) ≤
        endpointWeight κ m E τ r u (huntDensity exit scale loc (2*sqrt τ) x z) y := by
  let p := neutralTipValue
  have hp : 0<p := actual_neutral_tip.1
  have near := (actual_neutral_tip.2.eventually_const_lt (half_lt_self hp)).and
    (actual_neutral_tip.2.eventually_lt_const (show p<2*p by linarith))
  obtain ⟨ε,he,inside⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp near
  let δ := min (ε/2) (a/2)
  have hd : 0<δ := lt_min (half_pos he) (half_pos ha)
  have hδ : δ≤a/2 := min_le_right ..
  have ed : δ<ε := (min_le_left ..).trans_lt (half_lt_self he)
  have h₁ : δ≤1 := by linarith
  obtain ⟨k,hk',heat⟩ := two_lifts_lower hk (half_pos hd) M
  let K := 384 / heatConstant
  have hK : 0<K := by unfold K heatConstant; positivity
  let D := (δ/2)^4/4*K*exp (-(abs (E-2*m))*(abs T))*k
  refine ⟨δ,hd,hδ,D,by dsimp [D]; positivity,?_⟩
  intro r hr u hu y hy τ hτ scaleτ x z hx hz exit mass scale loc ms ml ok
  have up := (half_pos hd).trans_le hu.1
  have pr := inside (show r∈Ioo 0 ε from ⟨hr.1,hr.2.trans ed⟩)
  have pu := inside (show u∈Ioo 0 ε from ⟨up,hu.2.trans_lt ed⟩)
  change p/2<neutralProfile r ∧ neutralProfile r<2*p at pr
  change p/2<neutralProfile u ∧ neutralProfile u<2*p at pu
  have pr0 := (half_pos hp).trans pr.1
  have profile : neutralChargeDensity r = neutralProfile r^2 := by
    simp [neutralChargeDensity,physicalTipDensity,show r∈Ioc (0:ℝ) 1 from ⟨hr.1,hr.2.le.trans h₁⟩]
  have ref : (δ/2)^4/4*(r^4*neutralChargeDensity r) ≤ r^4*neutralProfile r*(u^4*neutralProfile u) := by
    rw [profile]
    have w := mul_le_mul (pow_le_pow_left₀ (half_pos hd).le hu.1 4)
      (show neutralProfile r/4≤neutralProfile u by linarith) (by positivity) (by positivity)
    convert mul_le_mul_of_nonneg_left w (show 0≤r^4*neutralProfile r by positivity) using 1
    ring
  have gr := hunt_density_lower exit mass scale loc ms ml ok ha cap scaleτ
    (hx ▸ hr.2.le.trans hδ) (hz ▸ hu.2.trans hδ)
  have time : exp (-(abs (E-2*m))*(abs T)) ≤ exp ((E-2*m)*τ) := by
    apply exp_le_exp.mpr
    have e := mul_le_mul_of_nonneg_right (neg_abs_le (E-2*m)) hτ.1
    have t := mul_le_mul_of_nonneg_left (hτ.2.trans (le_abs_self T)) (abs_nonneg (E-2*m))
    linarith
  have s := heat u ⟨hu.1,hu.2.trans h₁⟩ r ⟨hr.1,hr.2.le.trans h₁⟩ y hy
  have a0 : 0≤(δ/2)^4/4*(r^4*neutralChargeDensity r) := by rw [profile]; positivity
  have e₁ := mul_le_mul ref gr hK.le (a0.trans ref)
  have e₂ := mul_le_mul e₁ time (exp_pos _).le ((mul_nonneg a0 hK.le).trans e₁)
  have e₃ := mul_le_mul e₂ s hk'.le ((mul_nonneg (mul_nonneg a0 hK.le) (exp_pos _).le).trans e₂)
  unfold endpointWeight D
  convert e₃ using 1
  ring

end UV.ClosedReturn
