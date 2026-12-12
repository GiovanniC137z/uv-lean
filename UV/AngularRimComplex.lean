import UV.AngularRimJump

import UV.ScalarLineSide
/-! Boundary convergence for the massless stable half with a complex test. -/
noncomputable section
namespace UV.SectorPlane.AngularRim
open MeasureTheory Real Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] (diamond : Plane E)

def line (ε : Evolution) (a : ℝ) (h : Height) (q : Chart) :=
  diamond.stableHalfCoefficient ε a (shellSquare q.1 q.2) h *
  diamond.poleCoefficient ε h (shellSquare q.1 q.2)

def pair (ε : Evolution) (a : ℝ) (f : Chart → ℂ) (h : ℝ) :=
  if hh : 0 < h then ∫ q, line diamond ε a ⟨h,hh⟩ q * f q else 0

theorem line_integrable (ε : Evolution) (a : ℝ) (h : Height)
    {f : Chart → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun q => line diamond ε a h q * f q) := by
  have hl : Continuous (line diamond ε a h) :=
    ((diamond.stable_half_coefficient_continuous ε a h).comp shellSquare_continuous).mul
      ((diamond.pole_coefficient_continuous ε h).comp shellSquare_continuous)
  exact (hl.mul hf).integrable_of_hasCompactSupport (hs.mul_left (f := line diamond ε a h))

theorem pair_split (ε : Evolution) (a : ℝ) {f : Chart → ℂ}
    (hf : Continuous f) (hs : HasCompactSupport f) (h : ℝ) :
    pair diamond ε a f h =
      diamond.masslessStablePairing ε a (fun q => (f q).re) h +
      diamond.masslessStablePairing ε a (fun q => (f q).im) h * Complex.I := by
  by_cases hp : 0 < h
  · simp only [pair,Plane.masslessStablePairing,hp,dite_true]
    exact (against (line diamond ε a ⟨h,hp⟩) f
      (line_integrable diamond ε a _ (Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp hf)) (hs.comp_left (g := fun z : ℂ => (z.re:ℂ)) (by simp)))
      (line_integrable diamond ε a _ (Complex.continuous_ofReal.comp
        (Complex.continuous_im.comp hf)) (hs.comp_left (g := fun z : ℂ => (z.im:ℂ)) (by simp)))).2
  simp [pair,Plane.masslessStablePairing,hp]

theorem complex_jump (εPos εNeg : Evolution) (hPos : diamond.eta εPos = 1)
    (hNeg : diamond.eta εNeg = -1) {a : ℝ} (ha : 0 ≤ a)
    {f : Chart → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun q => sine a q * f q) ∧
    Tendsto (fun h => pair diamond εPos a f h - pair diamond εNeg a f h) (𝓝[>] 0)
      (𝓝 ((∫ q, sine a q * f q) - 2 * (π:ℂ) * Complex.I * shell f)) := by
  have hr := Complex.continuous_re.comp hf
  have hi := Complex.continuous_im.comp hf
  have hsr := hs.comp_left (g := Complex.re) rfl
  have hsi := hs.comp_left (g := Complex.im) rfl
  have h := against (sine a) f (sine_real ha hr hsr) (sine_real ha hi hsi)
  refine ⟨h.1,?_⟩
  have lim := (diamond.massless_stable_jump εPos εNeg hPos hNeg ha hr hsr).add
    ((diamond.massless_stable_jump εPos εNeg hPos hNeg ha hi hsi).mul_const Complex.I)
  rw [h.2,shell]
  simp only [sine,Function.comp_def] at lim ⊢
  convert lim using 2
  · rw [pair_split diamond εPos a hf hs,pair_split diamond εNeg a hf hs]
    ring
  · ring

/-- The quotient-valued test is embedded on the same directed line as each
finite-height pole. The sine and full delta are reconstructed together. -/
theorem directed_complex_jump (εPos εNeg : Evolution) (hPos : diamond.eta εPos = 1)
    (hNeg : diamond.eta εNeg = -1) {a : ℝ} (ha : 0 ≤ a)
    {f : Chart → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun h : ℝ => if hp : 0 < h then
      (∫ q, directed (line diamond εPos a ⟨h,hp⟩ q) * directed (f q)) -
      (∫ q, directed (line diamond εNeg a ⟨h,hp⟩ q) * directed (f q)) else 0)
      (𝓝[>] 0) (𝓝 (directed ((∫ q, sine a q * f q) - 2 * (π:ℂ) * Complex.I * shell f))) := by
  have h := (complex_jump diamond εPos εNeg hPos hNeg ha hf hs).2
  apply (directed_shell_readout_continuous.continuousAt.tendsto.comp h).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  simp only [Function.comp_def,pair,hp,dite_true,←directed_mul]
  rw [directed_integral (line_integrable diamond εPos a ⟨t,hp⟩ hf hs),
    directed_integral (line_integrable diamond εNeg a ⟨t,hp⟩ hf hs)]
  apply UV.Carrier.quotientCharacterEquiv.injective
  simp [directed]

end UV.SectorPlane.AngularRim
