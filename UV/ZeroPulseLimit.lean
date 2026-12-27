import UV.ZeroPulseField
import UV.ZeroRestRead

/-! If a fixed incoming column were unchanged almost surely it
would be unchanged for every real pulse. Countable approximation
avoids an uncountable intersection of sets of full measure. -/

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


open UV.RelativeSoft.Chord UV.RelativeSpectrum UV.BoundedHop

variable (k : MeanZeroMode) (u : UnitVector V) (t : ℝ) (r : DepthPoint)
  (L s : ℝ)

theorem pick_near_pulse (hu : ⟪D.mom k,u.val⟫ = 0) {P : Sample → Prop}
    (hp : ∀ᵐ X ∂commonGaussian 4, P X) :
    ∃ X : ℕ → Sample, (∀ n, P (X n)) ∧ Tendsto (fun n =>
      picture D r.val (X n)) atTop (𝓝 (picture D r.val (pulse D k u t))) := by
  let Z := picture D r.val (pulse D k u t)
  have he (n : ℕ) : ∃ X, P X ∧ ‖picture D r.val X - Z‖ < (n+1:ℝ)⁻¹ := by
    by_contra! h
    have hm : commonGaussian 4 {X | ‖picture D r.val X-Z‖ < (n+1:ℝ)⁻¹} = 0 := by
      have ha : ∀ᵐ X ∂commonGaussian 4, ¬ ‖picture D r.val X-Z‖ < (n+1:ℝ)⁻¹ :=
        hp.mono fun X hx => not_lt.mpr (h X hx)
      rw [ae_iff] at ha
      simpa only [not_not] using ha
    unfold Z at hm
    rw [pulse_picture D k u t hu] at hm
    exact pulse_support D k u t hu r.property.1 (by positivity) hm
  choose X hp' hx using he
  refine ⟨X,hp',?_⟩
  have ht : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp ht) (fun _ => norm_nonneg _) (fun n => (hx n).le)

variable (X : ℕ → Sample) (Y : Sample)
  (ht : Tendsto (fun n => picture D r.val (X n)) atTop (𝓝 (picture D r.val Y)))

include ht in
theorem mark_limit (e : ℝ) (x q : V) (i j : Fin 4) :
    Tendsto (fun n => fourierMark 0 (sqrt r.val) e (rescaled D L s r (X n)).A x q i j)
      atTop (𝓝 (fourierMark 0 (sqrt r.val) e (rescaled D L s r Y).A x q i j)) := by
  let d := fun n => |L| * (2 * (|s| * ‖picture D r.val (X n)-picture D r.val Y‖))
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (((tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul |s|).const_mul 2).const_mul |L|
  let σ := sqrt r.val
  have h := ((hd.const_mul (2*|e|)).mul_const (liftCost σ 1)).mul_const (2*Gamma (5/2)/(2*σ))
  simp only [mul_zero,zero_mul] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun n => fourier_gap
      (rescaled D L s r (X n)) (rescaled D L s r Y) (δ:=d n) (by unfold d; positivity)
      (background_gap D L s r (X n) Y) rfl e x q i j)

include ht in
theorem pair_limit (e : ℝ) (x q : V) :
    Tendsto (fun n => entryPair 0 (sqrt r.val) e (rescaled D L s r (X n)).A x q)
      atTop (𝓝 (entryPair 0 (sqrt r.val) e (rescaled D L s r Y).A x q)) :=
  (mark_limit D r L s X Y ht e x q 0 0).add (mark_limit D r L s X Y ht e x q 0 2)

end UV.RelativeSoft.FlatPhoton