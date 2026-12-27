import UV.ZeroWickSums
import UV.ZeroAxialGrid
import UV.ZeroChargeJets
import UV.ZeroAnyTransfer

/-! The unregularized coefficients of the common-depth source. Both
external probes are the fixed transverse spatial unit vector. The link
of two quadratic tensors is the full transverse matrix contraction.
A single average is used for the vacuum division and photon inversion. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real UV.SectorPlane UV.HeatMaxwell
open UV.HeatLinkMarks UV.RelativeSoft
open scoped Topology
namespace UV.MarkedRay

set_option maxHeartbeats 1400000

def axialRow (κ α m z R : ℝ) (t : ℝ) (r : Depth) (i : Fin 4) :=
  mixedBox R⁻¹ r m (softDepthWidth κ α r) z (osAxis 2) (osAxis i) (externalQ t)

def externalLine (t : ℝ) := (‖externalQ t‖ ^ 2)⁻¹

/-- The three coordinates of the photon plane perpendicular to e₁.
The first is the geometric-time direction. -/
def linkedPair (κ α m z R : ℝ) (t : ℝ) (r : Depth) :=
  (∑ i ∈ ({0,2,3} : Finset (Fin 4)), axialRow κ α m z R t r i ^ 2) *
    externalLine t / boxVol R

def vacuumJet (κ α m z R : ℝ) (r : Depth) :=
  boxVol R / 2 * contractPair R (twoSource κ α m z maxwellFrame r)

def secondJet (κ α m z R : ℝ) (t : ℝ) (r : Depth) :=
  externalLine t ^ 2 / boxVol R * extractSlots
    (linearSlots 0 0 0 (boxVol R * probeWeight 2 * axialRow κ α m z R t r 2))

def fourthJet (N : ℕ) (κ α m z R : ℝ) (t : ℝ) (r : Depth) :=
  externalLine t ^ 2 / boxVol R *
    pairRead (shiftedFourth (boxVol R) (axialRow κ α m z R t r 2))
      (contractPair R (twoSource κ α m z maxwellFrame r))
      (contractPair R (fourSource N κ α m z maxwellFrame (externalQ t) r))
      (linkedPair κ α m z R t r)

/-- Solve the inverse-series recurrence with constant coefficient c.
At this order the linear coefficient of the photon correction vanishes. -/
def inverseFourth (c b d : ℝ) : ℝ :=
  let h₀ := c⁻¹
  let h₂ := -(b * h₀) / c
  (-(b * h₂ + d * h₀) / c)

def sourceProper (μ : Measure Depth) (N : ℕ) (κ α m z R : ℝ) (t : ℝ) :=
  let b := ∫ r, secondJet κ α m z R t r ∂μ
  let d := (∫ r, fourthJet N κ α m z R t r ∂μ) - (∫ r, vacuumJet κ α m z R r ∂μ) * b
  (-inverseFourth (externalLine t) b d)

theorem inverse_fourth_formula (c b d : ℝ) :
    -inverseFourth c b d = d / c ^ 2 - b ^ 2 / c ^ 3 := by
  simp only [inverseFourth, div_eq_mul_inv, inv_pow]
  ring

theorem external_line (t : ℝ) :
    externalLine t = (t ^ 2)⁻¹ := by
  rw [externalLine, externalQ, heatSectorCoordinates.norm_map, softRayMomentum_norm, sq_abs]

variable {κ α m R z : ℝ} {N : ℕ}

theorem axial_row (hκ : 0 < κ) (hm : 0 < m) (α z R : ℝ) (t : ℝ) (r : Depth) (i : Fin 4) :
    axialRow κ α m z R t r i =
      if (2 : Fin 4) = i then twoMarks κ α m z R t r else 0 := by
  exact transverse_scalar hm (sqrt_pos.mpr (softDepthWidthSq_pos hκ r))
    R⁻¹ r z t (j := i) (by decide : (2 : Fin 4) ≠ 1)

theorem linked_pair (hκ : 0 < κ) (hm : 0 < m) (α z R : ℝ) (t : ℝ) (r : Depth) :
    linkedPair κ α m z R t r =
      twoMarks κ α m z R t r ^ 2 * externalLine t / boxVol R := by
  simp [linkedPair, axial_row hκ hm]

theorem source_jets (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hR : 1 ≤ R) (hn : 4 ≤ N) (z : ℝ) (t : ℝ) :
    let c := externalLine t
    let k := twoMarks κ α m z R t
    let u := oneLoop κ α m z R t
    let v := vacuumTerm κ α m z maxwellFrame R
    vacuumJet κ α m z R = v ∧
    secondJet κ α m z R t = (fun r => c ^ 2 * k r) ∧
    fourthJet N κ α m z R t = (fun r => c ^ 2 * u r + c ^ 3 * k r ^ 2 + v r * (c ^ 2 * k r)) := by
  intro c k u v
  have hp := zero_lt_one.trans_le hR
  have hV : 0 < boxVol R := by unfold boxVol; positivity
  refine ⟨funext (fun r => two_contraction hκ hα hm z maxwellFrame hR r),?_,?_⟩
  · funext r
    rw [secondJet, shifted_pair, probe_weights.1, axial_row hκ hm, if_pos rfl]
    unfold c k
    field_simp
  · funext r
    rw [fourthJet, linked_pair hκ hm, axial_row hκ hm, if_pos rfl,
      conditional_contraction hV, four_contraction hκ hα hm z maxwellFrame hR (externalQ t) r hn,
      two_contraction hκ hα hm z maxwellFrame hR r]
    rfl

theorem source_equals_wick (μ : Measure Depth) (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hR : 1 ≤ R) (hn : 4 ≤ N) (z t : ℝ) :
    sourceProper μ N κ α m z R t =
      wickFourth μ (oneLoop κ α m z R t) (vacuumTerm κ α m z maxwellFrame R)
        (twoMarks κ α m z R t) t := by
  obtain ⟨hv,hb,hd⟩ := source_jets hκ hα hm hR hn z t
  simp only [sourceProper,inverse_fourth_formula,hv,hb,hd,external_line,wickFourth]

theorem source_equals_proper (μ : Measure Depth) (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hR : 1 ≤ R) (hn : 4 ≤ N) (z : ℝ) (j : Fin 4) :
    sourceProper μ N κ α m z R (softRayIndex j / R) =
      proper μ κ α m z (fun _ => maxwellFrame) R j :=
  source_equals_wick μ hκ hα hm hR hn z _

variable (μ : Measure Depth) [IsProbabilityMeasure μ]

theorem photon_coefficient (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hμ : ∀ n : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ n) μ)
    (hR : 1 ≤ R) (hn : 4 ≤ N) (z t : ℝ) (ht : 0 < t) :
    sourceProper μ N κ α m z R t =
      (∫ r, oneLoop κ α m z R t r ∂μ) +
      covariance (vacuumTerm κ α m z maxwellFrame R) (twoMarks κ α m z R t) μ +
      variance (twoMarks κ α m z R t) μ / t ^ 2 := by
  rw [source_equals_wick μ hκ hα hm hR hn]
  obtain ⟨hu,hv,hk⟩ := any_wick μ hκ hα hm hμ z hR t
  exact softFourth_from_common_vacuum (hu.integrable one_le_two) hv hk ht.ne'

/-- The four actual bare soft responses have a strictly positive
weighted limit after scaling by R⁻². Unboundedness persists for every
positive mass, hence also at any mass selected by one-loop matching. -/
theorem common_depth_obstruction (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hμ : ∀ n : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ n) μ)
    (htip : ChargesDepthTip μ) (hz : z ≠ 0) (hn : 4 ≤ N) :
    Tendsto (fun R : ℝ => R⁻¹ ^ 2 * ∑ j, softRayWeight j * sourceProper μ N κ α m z R (softRayIndex j / R))
      atTop (𝓝 ((25 : ℝ) / 48 * variance (commonDepthContinuumCoeff κ α m z) μ)) ∧
    0 < (25 : ℝ) / 48 * variance (commonDepthContinuumCoeff κ α m z) μ ∧
    ∀ R₀ C : ℝ, ∃ R ≥ R₀, 1 ≤ R ∧ ∃ j, C < |sourceProper μ N κ α m z R (softRayIndex j / R)| := by
  obtain ⟨hl,hp,hb⟩ := proper_limit μ hκ hα hm hμ htip hz (fun _ => maxwellFrame)
  refine ⟨hl.congr' ?_,hp,?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    simp only [source_equals_proper μ hκ hα hm hR hn]
  · intro R₀ C
    obtain ⟨R,h₀,hR,j,hj⟩ := hb R₀ C
    exact ⟨R,h₀,hR,j,by rwa [source_equals_proper μ hκ hα hm hR hn]⟩

end UV.MarkedRay
