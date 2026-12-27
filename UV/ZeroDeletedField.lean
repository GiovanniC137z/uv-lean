import UV.ZeroDampedBlock

/-! Uniform field comparison after omitting at most two standing
waves on one physical reciprocal shell. The cover coordinate and
all unit polarization vectors stay fixed throughout. -/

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

variable {waveNum : ℝ} {S : Finset MeanZeroMode} (hs : S.card ≤ 2)
  (hShell : ∀ k ∈ S, ‖D.mom k‖ = waveNum) {X : Sample} (hx : X ∈ regularSet)

set_option maxHeartbeats 1200000

include hs hShell hx

theorem component_gap (r : DepthPoint) (u : UnitVector V) :
    ‖component D r.val u X-component D r.val u (remove S X)‖ ≤
      2 * (rawCost D * size r X * (attenuation r waveNum)^12) := by
  have he (k) : term D r.val u (remove S X) k = if k ∈ S then 0 else term D r.val u X k := by
    rw [term,remove_read S hx]
    split <;> simp [term]
  unfold component
  rw [←(term_summable D r.property.1 u X).of_norm.tsum_sub
    (term_summable D r.property.1 u (remove S X)).of_norm]
  rw [tsum_eq_sum (s:=S) (fun k hk => by rw [he,if_neg hk,sub_self])]
  apply (norm_sum_le ..).trans
  have h (k) (hk : k ∈ S) :
      ‖term D r.val u X k - term D r.val u (remove S X) k‖ ≤
        rawCost D * size r X * (attenuation r waveNum)^12 := by
    rw [he,if_pos hk,sub_zero,←hShell k hk]
    exact term_discount D r u X k
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have ha := rawCost_nonneg D
  have hb := zero_le_one.trans (size_one r X)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

theorem field_gap (r : DepthPoint) (s : ℝ) (x : V) :
    ‖field D s r.val X x-field D s r.val (remove S X) x‖ ≤
      (4 * |s| * rawCost D) * size r X * ((attenuation r waveNum)^2)^6 := by
  let M := |s| * (2 * (rawCost D * size r X * (attenuation r waveNum)^12))
  let v := field D s r.val X x-field D s r.val (remove S X) x
  have ha := rawCost_nonneg D
  have hb := zero_le_one.trans (size_one r X)
  have hm : 0 ≤ M := by unfold M; positivity
  have h (i : Fin 4) : ‖v i‖ ≤ M := by
    let y := coverPoint (pull D x)
    have hc := (ContinuousMap.norm_coe_le_norm
      (component D r.val (osAxis i) X-component D r.val (osAxis i) (remove S X)) y).trans
        (component_gap D hs hShell hx r (osAxis i))
    change ‖s * component D r.val (osAxis i) X y -
      s * component D r.val (osAxis i) (remove S X) y‖ ≤ _
    rw [←mul_sub,norm_mul,Real.norm_eq_abs s]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  suffices ‖v‖ ≤ 2*M by exact this.trans_eq (by unfold M; ring)
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  apply (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)).trans
  simp
  nlinarith

end UV.RelativeSoft.FlatPhoton