import UV.NextSameSideShell
import UV.SmoothReflection
import UV.PositiveLayerContour

/-! Local smooth tests for directed coincident poles. The error estimate
is needed only on the support of each individual test near zero height. -/
noncomputable section
namespace UV.SectorPlane
open MeasureTheory Real Set Filter UV.Carrier
open scoped ContDiff Topology NNReal

theorem smooth_shell_increment {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ L : ℝ≥0, LipschitzWith L (deriv f) ∧
      ∀ D, ‖evenShellTest f D - f 0‖ ≤ (L : ℝ) * D^2 := by
  have h2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hd : ContDiff ℝ 1 (deriv f) := h2.deriv'
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs.deriv hd (by norm_num)
  have hd' (D) := ((hf.differentiable (by simp)) D).hasDerivAt
  exact ⟨L,hL,shell_even_increment_le hd' hL⟩

theorem Plane.smooth_shell_limits {E : Type*} [NormedAddCommGroup E] (d : Plane E) (ε : Evolution)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    let fp := ∫ D in Ioi (0:ℝ), symmetricTest (deriv f) D
    Tendsto (fun h : ℝ =>
      (∫ D, sameSideReal h D * f D, d.eta ε * ∫ D, sameSideImag h D * f D))
      (𝓝[>] (0:ℝ)) (𝓝 (fp, -d.eta ε * (π * deriv f 0))) ∧
    Tendsto (fun h : ℝ => (∫ D, oppositeShellKernel h D * f D) - π/h * f 0)
      (𝓝[>] (0:ℝ)) (𝓝 fp) := by
  dsimp only
  obtain ⟨_,hl,hb⟩ := smooth_shell_increment hf hs
  have hd (D) := ((hf.differentiable (by simp)) D).hasDerivAt
  obtain ⟨_,hC⟩ := hf.continuous.bounded_above_of_compact_support hs
  rw [← shell_finite_part_eq_symmetric_derivative hd hs hl]
  exact ⟨d.same_side_pole_square_test_limit ε hd hs hl,
    opposite_shell_finite_part_limit hf.continuous hC (fun D _ => hb D)⟩

def LocalSmall (r : ℝ → ℝ → ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ h in 𝓝[>] 0, ∀ y ∈ K, ‖r h y‖ ≤ h * e h

def shellPair (a b : ℝ → ℝ) (r : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (h : ℝ) :=
  ∫ y, oppositeShellKernel h y * ((a y+h*b y+r h y)*f y)

theorem local_opposite {a b : ℝ → ℝ} {r : ℝ → ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : Continuous b) (hr : ∀ h > 0, Measurable (r h))
    (he : LocalSmall r) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Tendsto (fun h => shellPair a b r f h - π/h * (a 0 * f 0))
      (𝓝[>] 0) (𝓝 ((∫ y, shellFinitePartTest (fun x => a x*f x) y) + π*(b 0*f 0))) ∧
    (a 0 * f 0 ≠ 0 → ∀ L, ¬ Tendsto (shellPair a b r f) (𝓝[>] 0) (𝓝 L)) := by
  classical
  obtain ⟨e,te,hg⟩ := he _ hs
  obtain ⟨B,hB⟩ := hf.continuous.bounded_above_of_compact_support hs
  have hB' := (norm_nonneg _).trans (hB 0)
  let good (h : ℝ) := ∀ y ∈ tsupport f, ‖r h y‖ ≤ h * e h
  let rem (h y : ℝ) := if good h then r h y * f y else 0
  have hmeas (h : ℝ) (hh : 0 < h) : Measurable (rem h) := by
    by_cases hq : good h
    · simpa [rem,hq] using (hr h hh).mul hf.continuous.measurable
    · simp [rem,hq,measurable_const]
  have hunif (h : ℝ) (hh : 0 < h) (y : ℝ) : ‖rem h y‖ ≤ h * (|e h| * B) := by
    by_cases hq : good h
    · by_cases hy : y ∈ tsupport f
      · unfold rem; rw [if_pos hq,norm_mul,← mul_assoc]
        exact mul_le_mul ((hq y hy).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hh.le))
          (hB y) (norm_nonneg _) (by positivity)
      · simp only [rem, image_eq_zero_of_notMem_tsupport hy, mul_zero, ite_self,norm_zero]
        positivity
    · unfold rem; rw [if_neg hq,norm_zero]
      positivity
  have hs₀ : HasCompactSupport (fun y => a y*f y) := hs.mul_left
  have hs₁ : HasCompactSupport (fun y => b y*f y) := hs.mul_left
  obtain ⟨_,h₀⟩ := (ha.continuous.mul hf.continuous).bounded_above_of_compact_support hs₀
  obtain ⟨_,h₁⟩ := (hb.mul hf.continuous).bounded_above_of_compact_support hs₁
  obtain ⟨_,_,hq⟩ := smooth_shell_increment (ha.mul hf) hs₀
  have hx := opposite_shell_height_expansion (ha.continuous.mul hf.continuous)
    (hb.mul hf.continuous) h₀ h₁ (fun y _ => hq y) hmeas hunif
    (by simpa using te.abs.mul_const B)
  have eq : (fun h => ∫ y, oppositeShellKernel h y * (a y*f y + h*(b y*f y) + rem h y))
      =ᶠ[𝓝[>] 0] shellPair a b r f := by
    filter_upwards [hg] with h hg'
    unfold shellPair
    apply integral_congr_ae
    filter_upwards with y
    unfold rem; rw [ if_pos (show good h from hg')]
    ring
  exact ⟨hx.1.congr' (eq.sub (EventuallyEq.refl _ _)), fun hn L ht =>
    hx.2 hn L (ht.congr' eq.symm)⟩

theorem local_opposite_iff {a b : ℝ → ℝ} {r : ℝ → ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : Continuous b) (hr : ∀ h > 0, Measurable (r h))
    (he : LocalSmall r) :
    (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∃ L : ℝ, Tendsto (shellPair a b r f) (𝓝[>] 0) (𝓝 L)) ↔ a 0 = 0 := by
  constructor
  · intro h
    let f := timeProbeBump 0
    have hf : f 0 = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
    obtain ⟨L,hL⟩ := h f f.contDiff f.hasCompactSupport
    by_contra hne
    exact (local_opposite ha hb hr he f.contDiff f.hasCompactSupport).2
      (by rw [hf,mul_one]; exact hne) L hL
  · intro h f hf hs
    exact ⟨(∫ y, shellFinitePartTest (fun x => a x*f x) y) + π*(b 0*f 0),
      by simpa [h] using (local_opposite ha hb hr he hf hs).1⟩

theorem Plane.smooth_orderers {E : Type*} [NormedAddCommGroup E]
    (d : Plane E) {β b M₂ r r' : ℝ} (hβ : 0<β) (hb₀ : 0<b) (hb : b<M₂)
    (hr : 0≤r) (hr' : 0≤r') {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    let ν := RevisionSpectrum.resumeBulkBoundaryMeasure β b M₂
    let A := layerSpectralEntry β b M₂ r r'
    let G := fun α (h : Height) => d.spectralContourPair (d.s.contourBranch α) h ν A f
    Tendsto (fun h => G .ascending h + G .descending h) poleBoundaryHeights
      (𝓝 (directed (((2 * π * ∫ s,A s*f s ∂ν : ℝ) : ℂ)))) := by
  obtain ⟨_,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hf (by simp)
  exact (d.positive_layer_contour_orderers hβ hb₀ hb hr hr' hL hs).2


end UV.SectorPlane
