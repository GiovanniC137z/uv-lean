import UV.ThermalPairPhotonWeight
import UV.ContinueHeatMaxwellQuotient

/-! Finite-box spectral test for the physical transverse magnetic readout.
The curl multiplies its potential covariance by the squared spatial wave
number. The nonzero carrier and spatial components are both 1/R on the
torus of period 2πR. -/
noncomputable section
namespace UV.RevisionSpectrum
open MeasureTheory Filter Set Real UV.SectorPlane
open scoped Topology ENNReal InnerProductSpace

/-- The mode in the manuscript has the first spatial direction, while
its unit polarization is the second. A nonzero curl multiplies the
transverse covariance by k². -/
theorem magnetic_unit_test (k : ℝ) :
    let p : Spatial := k • EuclideanSpace.single 0 1
    let ε : UnitVector Spatial := ⟨EuclideanSpace.single 1 1,by simp⟩
    ⟪p,ε.val⟫_ℝ = 0 ∧ ‖p‖^2 * ‖ε.val‖^2 - ⟪p,ε.val⟫_ℝ^2 = k^2 := by
  intro p ε
  have orth : ⟪p,ε.val⟫_ℝ = 0 := by simp [p,ε,real_inner_smul_left,EuclideanSpace.inner_single_left]
  rw [orth]
  simp [p,ε,norm_smul,sq_abs]

/-- Inversion preserves a nonzero second-order weak-charge correction
and fixes its sign and normalization in the covariance. -/
theorem weak_charge_inverse {a c : ℝ} (ha : a≠0) (F : ℝ→ℝ)
    (h : Tendsto (fun e => (F e-a)/e^2) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun e => ((F e)⁻¹-a⁻¹)/e^2) (𝓝[≠] 0) (𝓝 (-c/a^2)) := by
  have negligible : Tendsto (fun e : ℝ => e^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have restored := (h.mul negligible).add_const a
  have ne : ∀ᶠ e : ℝ in 𝓝[≠] 0, e≠0 := self_mem_nhdsWithin
  have base : Tendsto F (𝓝[≠] 0) (𝓝 a) := by
    simp only [mul_zero,zero_add] at restored
    apply restored.congr'
    filter_upwards [ne] with e he
    field_simp [he]
    ring
  have good := base.eventually_ne ha
  have lim := h.neg.div (base.mul_const a) (mul_ne_zero ha ha)
  rw [←sq] at lim
  apply lim.congr'
  filter_upwards [good,ne] with e hF he
  dsimp
  field_simp [ha,hF,he]
  ring

/-- If unit-normalized transverse data recover the free ultraviolet tail
through little-o(x⁻³), a change in just one nonzero Matsubara sample
excludes *any* positive squared-frequency measure for the unnormalized
magnetic readout. No probability or moment assumption is made on it. -/
theorem scaled_magnetic_obstruction {β k : ℝ} (hβ : 0<β) (hk : k≠0) (G : ℕ→ℝ) :
    let x := fun n : ℕ => (2*π/β*((n:ℝ)+1))^2
    Tendsto (fun n => (x n)^3 * (G n-(x n+k^2)⁻¹)) atTop (𝓝 0) →
    (∃ n, G n ≠ (x n+k^2)⁻¹) →
    ¬ ∃ ρ : Measure ℝ, (∀ᵐ s ∂ρ, 0≤s) ∧
      (∀ n, Integrable (fun s => (x n+s)⁻¹) ρ) ∧
      ∀ n, k^2 * G n = ∫ s, (x n+s)⁻¹ ∂ρ := by
  rintro x tail ⟨n,changed⟩ ⟨ρ,pos,integ,mag⟩
  let w := ENNReal.ofReal (k^2)⁻¹
  let μ := w • ρ
  have hs : ∀ᵐ s ∂μ, 0≤s := Measure.ae_smul_measure pos w
  have hi (j) : Integrable (fun s => (x j+s)⁻¹) μ := (integ j).smul_measure ENNReal.ofReal_ne_top
  have eq (j) : (∫ s, (x j+s)⁻¹ ∂μ) = G j := by
    rw [show μ = w • ρ from rfl,integral_smul_measure,←mag]
    simp [w,ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg k)),smul_eq_mul,inv_mul_cancel_left₀ (pow_ne_zero 2 hk)]
  obtain ⟨hx,mono,unb⟩ := ThermalPair.matsubara_samples hβ
  have rigid := sampled_photon_spectral_rigidity μ (k^2) (sq_nonneg k) hs x hx mono unb hi
    (by simpa only [eq] using tail)
  apply changed
  rw [←eq n,rigid,integral_dirac]

/-- A nonzero inverse two-point coefficient at the first carrier sample
is enough on a fixed box. The charge neighbourhood can depend on the box. -/
theorem weak_charge_magnetic_test {β k c : ℝ} (hβ : 0<β) (hk : k≠0) (hc : c≠0) (F : ℝ→ℕ→ℝ) :
    let x := fun n : ℕ => (2*π/β*((n:ℝ)+1))^2
    Tendsto (fun e => (F e 0 - (x 0+k^2))/e^2) (𝓝[≠] 0) (𝓝 c) →
    (∀ᶠ e in 𝓝[≠] 0, Tendsto (fun n => (x n)^3*((F e n)⁻¹-(x n+k^2)⁻¹)) atTop (𝓝 0)) →
    ∀ᶠ e in 𝓝[≠] 0, ¬ ∃ ρ : Measure ℝ, (∀ᵐ s ∂ρ, 0≤s) ∧
      (∀ n, Integrable (fun s => (x n+s)⁻¹) ρ) ∧ ∀ n, k^2*(F e n)⁻¹ = ∫ s, (x n+s)⁻¹ ∂ρ := by
  intro x quad tail
  have a : 0 < x 0+k^2 := add_pos_of_pos_of_nonneg ((ThermalPair.matsubara_samples hβ).1 0) (sq_nonneg k)
  have inv := weak_charge_inverse a.ne' (fun e => F e 0) quad
  have nz := inv.eventually_ne (div_ne_zero (neg_ne_zero.mpr hc) (pow_ne_zero _ a.ne'))
  filter_upwards [nz,tail] with e he htail
  apply scaled_magnetic_obstruction hβ hk _ htail
  exact ⟨0,sub_ne_zero.mp (fun z => he (by rw [z,zero_div]))⟩

/-- For all sufficiently large cubic periods, convergence of the scaled box
coefficient to the computed strictly positive continuum coefficient gives the
obstruction on a punctured charge interval specific to each box. -/
theorem large_box_magnetic_test {m a : ℝ} (hm : 0<m) (ha : 0<a)
    (B : ℝ→ℝ) (F : ℝ→ℝ→ℕ→ℝ)
    (bulk : Tendsto (fun R => (R^2/2)*B R) atTop (𝓝 (UV.HeatMaxwell.heatTransverseSoftCoefficient m a))) :
    let β := fun R : ℝ => 2*π*R
    let k := fun R : ℝ => R⁻¹
    let x := fun (R : ℝ) (n : ℕ) => (2*π/β R*((n:ℝ)+1))^2
    (∀ᶠ R : ℝ in atTop, Tendsto (fun e => (F R e 0-(x R 0+(k R)^2))/e^2) (𝓝[≠] 0) (𝓝 (B R))) →
    (∀ᶠ R : ℝ in atTop, ∀ᶠ e in 𝓝[≠] 0,
      Tendsto (fun n => (x R n)^3*((F R e n)⁻¹-(x R n+(k R)^2)⁻¹)) atTop (𝓝 0)) →
    ∀ᶠ R : ℝ in atTop, ∀ᶠ e in 𝓝[≠] 0, ¬ ∃ ρ : Measure ℝ, (∀ᵐ s ∂ρ, 0≤s) ∧
      (∀ n, Integrable (fun s => (x R n+s)⁻¹) ρ) ∧
      ∀ n, (k R)^2*(F R e n)⁻¹ = ∫ s, (x R n+s)⁻¹ ∂ρ := by
  intro β k x box tail
  have positive := bulk.eventually (Ioi_mem_nhds (UV.HeatMaxwell.heatTransverseSoftCoefficient_pos hm ha))
  filter_upwards [eventually_gt_atTop (0:ℝ),positive,box,tail] with R hR hB hbox htail
  have b : B R≠0 := fun z => by simp [z] at hB
  exact weak_charge_magnetic_test (β:=β R) (k:=k R) (mul_pos (by positivity) hR)
    (inv_ne_zero hR.ne') b (F R) hbox htail

end UV.RevisionSpectrum
