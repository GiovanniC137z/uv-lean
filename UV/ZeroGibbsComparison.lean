import UV.ZeroGibbs
import UV.ZeroRelativeVariation

/-! Removing either or both real modes at a given frequency
perturbs the untruncated Gibbs weight by an exponentially small
quantity at fixed radius. Constants do not depend on the frequency. -/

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

open UV.RelativeSoft.Chord UV.RelativeSoft.ChordUnits

set_option maxHeartbeats 1500000

theorem gibbs_comparison {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) (s e : ℝ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (r : DepthPoint) (waveNum : ℝ), 0 ≤ waveNum →
      ∀ (S : Finset MeanZeroMode), S.card ≤ 2 → (∀ k ∈ S, ‖D.mom k‖ = waveNum) →
      ∀ X ∈ regularSet,
        |gibbs D κ m s e (r,X) - gibbs D κ m s e (r,remove S X)| ≤
          A * exp (B/r.val^2) * (size r X)^15 * (attenuation r waveNum)^4 := by
  let L := sqrt κ
  have hL : 0 < L := sqrt_pos.mpr hκ
  let C := L * (4 * |s| * rawCost D)
  let P := rescaledCost D L s + C
  have hC : 0 ≤ C := by
    have := rawCost_nonneg D
    unfold C
    positivity
  have hR := rescaledCost_one D L s
  have hP : 1 ≤ P := hR.trans (le_add_of_nonneg_right hC)
  have hP0 := zero_le_one.trans hP
  obtain ⟨A,B,hA,hB,H⟩ := determinant_gap (D.dilate hL) (mul_pos hL hm) e
  refine ⟨A*P^15,B,by positivity,hB,?_⟩
  intro r waveNum hl S hs hShell X hx
  let b := rescaled D L s r X
  let c := rescaled D L s r (remove S X)
  let w := attenuation r waveNum
  have hw := attenuation_range r hl
  have hw₁ : 0 < w := hw.1
  have hw₂ : w ≤ 1 := hw.2
  have hg := zero_le_one.trans (size_one r X)
  have hb : b.R ≤ P * size r X :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hg
  have hc : c.R ≤ P * size r X := by
    apply le_trans _ hb
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (remove_size S hx) (by positivity))
      (zero_le_one.trans hR)
  have hσ : b.σ^2 = r.val := sq_sqrt r.property.1.le
  have ht : (b.σ^2)⁻¹ ≤ P * size r X := by
    rw [hσ]
    exact (size_inv r X).trans (le_mul_of_one_le_left hg hP)
  have hf (x) : ‖b.A x-c.A x‖ ≤ C * size r X * (w^2)^6 := by
    change ‖L • field D s r.val X (L • x)-L • field D s r.val (remove S X) (L • x)‖ ≤ _
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg hL.le]
    exact (mul_le_mul_of_nonneg_left (field_gap D hs hShell hx r s (L • x)) hL.le).trans_eq
      (by unfold C w; ring)
  have h := H b c _ _ _ (mul_nonneg hC hg)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans hR)) hg)
    hb hc rfl ht (pow_pos hw₁ 2) (pow_le_one₀ hw₁.le hw₂) hf
  have h₄ : b.σ^4 = r.val^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hσ]
  unfold gibbs
  rw [scaled_equality D s r X hκ m e,scaled_equality D s r (remove S X) hκ m e,←Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (h.trans_eq (by rw [h₄]; unfold w; ring))

end UV.RelativeSoft.FlatPhoton