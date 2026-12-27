import UV.ZeroPulseLimit

/-! Transfer a hypothetical almost sure equality of columns to
a countable sequence of deterministic pulses. Differentiation is
then at fixed depth and fixed incoming momentum. No differentiation
of a normalized expectation is involved. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)


open UV.RelativeSoft.Chord UV.RelativeSpectrum

variable (k : MeanZeroMode) (u : UnitVector V) (r : DepthPoint)
  (L s e : ℝ) (q : V)

def probePair (X : Sample) (x : V) :=
  entryPair 0 (sqrt r.val) e (rescaled D L s r X).A x q

theorem pulse_pair {ν : Measure V} (hu : ⟪D.mom k,u.val⟫ = 0)
    (h : ∀ᵐ X ∂commonGaussian 4, ∀ᵐ x ∂ν,
      probePair D r L s e q X x = probePair D r L s 0 q X x) (t : ℝ) :
    ∀ᵐ x ∂ν, probePair D r L s e q (pulse D k u t) x =
      probePair D r L s 0 q (pulse D k u t) x := by
  obtain ⟨X,hx,ht⟩ := pick_near_pulse D k u t r hu h
  filter_upwards [ae_all_iff.mpr hx] with x hx'
  exact tendsto_nhds_unique ((pair_limit D r L s X _ ht e x q).congr'
    (Eventually.of_forall hx')) (pair_limit D r L s X _ ht 0 x q)

theorem pulse_dilation (hu : ⟪D.mom k,u.val⟫ = 0) (hk : 0 < k.val 0)
    (t : ℝ) (x : V) :
    probePair D r L s e q (pulse D k u t) x =
      probePair D r L s (e*t) q (pulse D k u 1) x := by
  let B := fun t => (rescaled D L s r (pulse D k u t)).A
  have he (y) : B t y = t • B 1 y := by
    dsimp only [B]
    rw [rescaled_cosine D k u _ hu hk,rescaled_cosine D k u _ hu hk,smul_smul]
    congr 1
    ring
  have hc (z) : chordPhase e (B t) x z = chordPhase (e*t) (B 1) x z := by
    simp only [chordPhase,he,real_inner_smul_right,intervalIntegral.integral_const_mul,mul_assoc]
  change entryPair 0 (sqrt r.val) e (B t) x q = entryPair 0 (sqrt r.val) (e*t) (B 1) x q
  simp only [entryPair,fourierMark,marked,pow_zero,one_mul,liftedEntry,hc]

theorem pulse_mark_zero {ν : Measure V} (hu : ⟪D.mom k,u.val⟫ = 0) (hk : 0 < k.val 0)
    (he : e ≠ 0)
    (h : ∀ᵐ X ∂commonGaussian 4, ∀ᵐ x ∂ν,
      probePair D r L s e q X x = probePair D r L s 0 q X x) :
    ∀ᵐ x ∂ν, entryPair 1 (sqrt r.val) 0 (rescaled D L s r (pulse D k u 1)).A x q = 0 := by
  let t := fun n : ℕ => (n+1:ℝ)⁻¹
  have ht : Tendsto (fun n => e*t n) atTop (𝓝[≠] 0) := by
    have hd : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp hd).const_mul e,
      Eventually.of_forall fun n => mul_ne_zero he (by unfold t; positivity)⟩
  filter_upwards [ae_all_iff.mpr (fun n => pulse_pair D k u r L s e q hu h (t n))] with x hx
  let b := rescaled D L s r (pulse D k u 1)
  have hf := (fourier_deriv b 0 0 x q 0 0).add (fourier_deriv b 0 0 x q 0 2)
  by_contra hn
  have ha := ht.eventually (hf.eventually_ne (c:=entryPair 0 (sqrt r.val) 0 b.A x q) hn)
  obtain ⟨n,hne⟩ := ha.exists
  apply hne
  have hy := hx n
  rw [pulse_dilation D k u r L s e q hu hk,pulse_dilation D k u r L s 0 q hu hk,zero_mul] at hy
  exact hy

end UV.RelativeSoft.FlatPhoton