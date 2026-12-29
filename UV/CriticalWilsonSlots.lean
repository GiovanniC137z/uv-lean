import UV.CriticalWilsonAngle
import UV.WilsonChargePhase
import UV.HeatLinkMaxwellProbe

/-! Exact linear readout on the original real Maxwell coordinates. Arbitrary finite slot sets obey the same sum-of-squares estimate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)
open UV.RelativeSoft.FlatPhoton
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical

def weights (r:ℝ) (u:UnitVector V) (B:MeanZeroMode→ℝ) (i:ModeSlot 4) :=
  if i.2.1=0 then exp (-r*‖D.mom i.1‖)*√2*
      compressedMaxwellWeight (fun _=>1) (D.mom i.1) u i.2.2 * B i.1 else 0

variable (u:UnitVector V) (B:MeanZeroMode→ℝ)

theorem weights_le (k:MeanZeroMode) (i:Fin 2 × Fin 4):
    (weights D r u B (k,i))^2 ≤ 2*(heatVariance D r k * B k ^2):=by
  let L := (ℝ ∙ D.mom k)ᗮ
  have hc : |(L.starProjection u.val) i.2|≤1 := (PiLp.norm_apply_le _ i.2).trans
      ((L.starProjection.le_opNorm _).trans (by rw [u.property,mul_one]; exact L.starProjection_norm_le))
  unfold weights
  split
  · have hw:|compressedMaxwellWeight (fun _=>1) (D.mom k) u i.2| ≤ ‖D.mom k‖⁻¹:=by
      unfold compressedMaxwellWeight
      rw [abs_mul,norm_one,one_div,abs_of_nonneg (by positivity : 0 ≤ ‖D.mom k‖⁻¹)]
      exact mul_le_of_le_one_right (by positivity) hc
    simp only [mul_pow,sq_sqrt (by norm_num:(0:ℝ)≤2)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2)
      (by positivity)) (sq_nonneg _)).trans_eq
    unfold heatVariance
    rw [div_eq_mul_inv]
    ring
  · unfold heatVariance
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity

theorem weights_sum {T:ℝ} (H:∀ F:Finset MeanZeroMode,∑ k∈F,heatVariance D r k * B k ^2 ≤ T)
    (G:Finset (ModeSlot 4)):
    ∑ i∈G,(weights D r u B i)^2 ≤ 16*T:=by
  let F:=G.image Prod.fst
  have h:G⊆F ×ˢ Finset.univ:=fun i hi=>Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hi,Finset.mem_univ _⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>sq_nonneg _)).trans
  rw [Finset.sum_product]
  apply le_trans _ (mul_le_mul_of_nonneg_left (H F) (by norm_num:(0:ℝ)≤16))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  apply (Finset.sum_le_sum (fun i _=>weights_le D (r:=r) u B k i)).trans_eq
  simp [Fintype.card_prod]
  ring

theorem weights_finite (F:Finset MeanZeroMode) (X:Sample):
    finiteLinear (F ×ˢ Finset.univ) (weights D r u B) X =
    ∑ k∈F,exp (-r*‖D.mom k‖)*raw D k u X * B k:=by
  unfold finiteLinear
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k _
  simp [weights,Fintype.sum_prod_type,raw,compressedGaussianPhoton,slot,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring


end UV.CriticalWilson
