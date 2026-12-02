import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The arbitrary-measure spectral-volume certificate
`eq:OQED-spectral-volume-certificate`, including the explicit shell-series
tail. Sublevel hypotheses use nonnegative integrals so that a divergent
integral cannot be hidden by a totalized real integral. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace UV

def spectralVolumeShell {X : Type*} (R : X → ℝ) (n : ℕ) : Set X :=
  {x | (n : ℝ) ≤ R x ∧ R x < (n : ℝ) + 1}

def spectralVolumeSeries (c N : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-c * n) * ((n : ℝ) + 2) ^ N

theorem spectralVolumeSeries_summable {c : ℝ} (hc : 0 < c) (N : ℝ) :
    Summable (spectralVolumeSeries c N) := by
  let k := Nat.ceil N
  have hs : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ k *
      Real.exp (-c * ((n + 2 : ℕ) : ℝ))) :=
    (summable_nat_add_iff 2).mpr (Real.summable_pow_mul_exp_neg_nat_mul k hc)
  have ht : Summable (fun n : ℕ => Real.exp (-c * n) * ((n : ℝ) + 2) ^ k) := by
    convert hs.mul_left (Real.exp (2 * c)) using 1
    funext n
    simp only [Nat.cast_add, Nat.cast_ofNat]
    have he : Real.exp (-c * n) = Real.exp (2 * c) * Real.exp (-c * ((n : ℝ) + 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    ring
  refine ht.of_nonneg_of_le (fun n => by unfold spectralVolumeSeries; positivity) ?_
  intro n
  unfold spectralVolumeSeries
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  simpa only [Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith : 1 ≤ (n : ℝ) + 2)
      (Nat.le_ceil N)

theorem spectralVolumeShell_measurable {X : Type*} [MeasurableSpace X]
    {R : X → ℝ} (hR : Measurable R) (n : ℕ) : MeasurableSet (spectralVolumeShell R n) :=
  (measurableSet_le measurable_const hR).inter (measurableSet_lt hR measurable_const)

theorem spectralVolumeShell_tail_cover {X : Type*} (R : X → ℝ)
    (hR : ∀ x, 0 ≤ R x) (K : ℕ) :
    {x | (K : ℝ) ≤ R x} = ⋃ n : ℕ, spectralVolumeShell R (K + n) := by
  ext x
  simp only [mem_setOf_eq, mem_iUnion, spectralVolumeShell]
  constructor
  · intro hx
    have hk : K ≤ Nat.floor (R x) := Nat.le_floor hx
    refine ⟨Nat.floor (R x) - K, ?_⟩
    rw [Nat.add_sub_of_le hk]
    exact ⟨Nat.floor_le (hR x), Nat.lt_floor_add_one _⟩
  · rintro ⟨n, hn, _⟩
    have hkn : (K : ℝ) ≤ (K + n : ℕ) := by exact_mod_cast Nat.le_add_right K n
    exact hkn.trans hn

/-- One shell is controlled by the source's polynomial sublevel bound. -/
theorem spectralVolume_shell_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {R W : X → ℝ} (hR : Measurable R)
    (hW : ∀ x, 0 ≤ W x) {C C₀ c N : ℝ}
    (hC : 0 ≤ C) (_hC₀ : 0 ≤ C₀) (hc : 0 < c)
    (hvolume : ∀ r : ℝ, 1 ≤ r →
      (∫⁻ x in {x | R x ≤ r}, ENNReal.ofReal (W x) ∂μ) ≤
        ENNReal.ofReal (C₀ * (1 + r) ^ N)) (n : ℕ) :
    (∫⁻ x in spectralVolumeShell R n,
      ENNReal.ofReal (C * Real.exp (-c * R x) * W x) ∂μ) ≤
      ENNReal.ofReal (C * C₀ * spectralVolumeSeries c N n) := by
  have hconst : 0 ≤ C * Real.exp (-c * n) := mul_nonneg hC (Real.exp_nonneg _)
  calc
    _ ≤ ∫⁻ x in spectralVolumeShell R n,
        ENNReal.ofReal ((C * Real.exp (-c * n)) * W x) ∂μ := by
      apply setLIntegral_mono' (spectralVolumeShell_measurable hR n)
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (hW x)
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hx.1 (neg_nonpos.mpr hc.le)
    _ = ENNReal.ofReal (C * Real.exp (-c * n)) *
        ∫⁻ x in spectralVolumeShell R n, ENNReal.ofReal (W x) ∂μ := by
      simp_rw [ENNReal.ofReal_mul hconst]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * n)) *
        ENNReal.ofReal (C₀ * ((n : ℝ) + 2) ^ N) := by
      apply mul_le_mul_left'
      calc
        _ ≤ ∫⁻ x in {x | R x ≤ (n : ℝ) + 1}, ENNReal.ofReal (W x) ∂μ :=
          lintegral_mono_set (fun x hx => hx.2.le)
        _ ≤ _ := by
          convert hvolume ((n : ℝ) + 1) (by have := Nat.cast_nonneg (α := ℝ) n; linarith) using 1
          congr 2
          ring
    _ = _ := by
      rw [← ENNReal.ofReal_mul hconst]
      congr 1
      unfold spectralVolumeSeries
      ring

/-- Explicit series bound for every integer exterior cutoff. This includes
the full integral at K=0 and retains every discrete spectral multiplicity
already present in the arbitrary positive measure μ. -/
theorem spectralVolume_tail_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {R W : X → ℝ} (hmR : Measurable R)
    (hR : ∀ x, 0 ≤ R x) (hW : ∀ x, 0 ≤ W x)
    {C C₀ c N : ℝ} (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hc : 0 < c)
    (hvolume : ∀ r : ℝ, 1 ≤ r →
      (∫⁻ x in {x | R x ≤ r}, ENNReal.ofReal (W x) ∂μ) ≤
        ENNReal.ofReal (C₀ * (1 + r) ^ N)) (K : ℕ) :
    (∫⁻ x in {x | (K : ℝ) ≤ R x},
      ENNReal.ofReal (C * Real.exp (-c * R x) * W x) ∂μ) ≤
      ∑' n : ℕ, ENNReal.ofReal (C * C₀ * spectralVolumeSeries c N (K + n)) := by
  rw [spectralVolumeShell_tail_cover R hR K]
  exact (lintegral_iUnion_le _ _).trans
    (ENNReal.tsum_le_tsum fun n => spectralVolume_shell_bound μ hmR hW hC hC₀ hc hvolume (K + n))

/-- The numerical tail beyond an arbitrary nonnegative radius is bounded
by the same series beginning at its natural floor. -/
theorem spectralVolume_real_tail_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {R W : X → ℝ} (hmR : Measurable R)
    (hR : ∀ x, 0 ≤ R x) (hW : ∀ x, 0 ≤ W x)
    {C C₀ c N r₀ : ℝ} (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hr₀ : 0 ≤ r₀)
    (hvolume : ∀ r : ℝ, 1 ≤ r →
      (∫⁻ x in {x | R x ≤ r}, ENNReal.ofReal (W x) ∂μ) ≤
        ENNReal.ofReal (C₀ * (1 + r) ^ N)) :
    (∫⁻ x in {x | r₀ ≤ R x},
      ENNReal.ofReal (C * Real.exp (-c * R x) * W x) ∂μ) ≤
      ∑' n : ℕ, ENNReal.ofReal
        (C * C₀ * spectralVolumeSeries c N (Nat.floor r₀ + n)) := by
  exact (lintegral_mono_set (fun x hx => (Nat.floor_le hr₀).trans hx)).trans
    (spectralVolume_tail_bound μ hmR hR hW hC hC₀ hc hvolume (Nat.floor r₀))

/-- Polynomial growth of weighted spectral sublevels gives actual absolute
integrability of every measurable graph obeying the residual exponential
envelope. The sublevel condition includes local infrared integrability. -/
theorem spectralVolume_graph_integrable {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] (μ : Measure X) {R W : X → ℝ} (hmR : Measurable R)
    (hR : ∀ x, 0 ≤ R x) (hW : ∀ x, 0 ≤ W x)
    {C C₀ c N : ℝ} (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hc : 0 < c)
    (hvolume : ∀ r : ℝ, 1 ≤ r →
      (∫⁻ x in {x | R x ≤ r}, ENNReal.ofReal (W x) ∂μ) ≤
        ENNReal.ofReal (C₀ * (1 + r) ^ N))
    {I : X → F} (hmI : AEStronglyMeasurable I μ)
    (hI : ∀ x, ‖I x‖ ≤ C * Real.exp (-c * R x) * W x) :
    Integrable I μ ∧
      (∫⁻ x, ENNReal.ofReal ‖I x‖ ∂μ) ≤
        ENNReal.ofReal (C * C₀ * ∑' n : ℕ, spectralVolumeSeries c N n) := by
  have hs := (spectralVolumeSeries_summable hc N).mul_left (C * C₀)
  have hb := spectralVolume_tail_bound μ hmR hR hW hC hC₀ hc hvolume 0
  simp only [Nat.cast_zero, Nat.zero_add] at hb
  have hset : {x | (0 : ℝ) ≤ R x} = univ := by ext x; simp [hR x]
  rw [hset, Measure.restrict_univ] at hb
  have hnorm : (∫⁻ x, ENNReal.ofReal ‖I x‖ ∂μ) ≤
      ∑' n : ℕ, ENNReal.ofReal (C * C₀ * spectralVolumeSeries c N n) :=
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hI x)).trans hb
  have hfin := lt_of_le_of_lt hnorm hs.tsum_ofReal_lt_top
  refine ⟨⟨hmI, ?_⟩, ?_⟩
  · rwa [hasFiniteIntegral_iff_norm]
  · rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg _ hs]
    · exact hnorm
    · intro n
      unfold spectralVolumeSeries
      positivity

end UV
