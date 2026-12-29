import UV.OpticalEndpointBundleScales

/-! A common square-integrable photon majorant for every mark at every time. Both orientations of self-contracted contacts can use it. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping Hopping.Window Gap Magnetic

theorem cell_budget (j:ℕ) :
    (∫⁻ z,M.transverseCell j z ∂photonLaw) ≤ ENNReal.ofReal (4*M.AT) := by
  have w:=M.leaf_pos j
  have u:=M.leaf_le j
  have a:=M.ha
  have d:=M.hd
  refine (lintegral_prod_le _).trans ?_
  rw [lintegral_count]
  simp only [transverseCell,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (ordered_torus_photon_time M.hd M.gap (M.leaf j) _).1,ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (ordered_torus_spatial_chord_budgets M.hd M.gap w).1)).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul pi_pos.le,
    ←ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h:=exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u zero_le_two)
    d.le)
  calc
    _≤ (2*M.leaf j/M.a)^2 * (π * ((26/M.d)*(exp (2*M.a*M.d)/(2*M.leaf j*M.d)^2))) := by
      gcongr
    _=4*M.AT:=by unfold AT;field_simp;ring

theorem depth_integral (n:ℕ) :
    (∫⁻ z,M.depthCover n z ∂photonLaw)≤ENNReal.ofReal (((n:ℝ)+1)*(4*M.AT)) := by
  unfold depthCover
  rw [lintegral_finset_sum _ (fun i _=>M.transverseCell_m i)]
  refine (Finset.sum_le_sum fun i _=>M.cell_budget i).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [←Nat.cast_add_one (R:=ℝ),ENNReal.ofReal_mul (p:=((n+1:ℕ):ℝ)) (by positivity),
    ENNReal.ofReal_natCast]

variable (p:M.Path) (hp:M.inside p) (h:Gap.envelope p≠⊤) (n:ℕ)

def fourCover (z:Photon):=M.depthCover n z+M.deepScalar p hp h (3*n) z
def fourRate:=(n+1:ℝ)*(4*M.AT)+M.scalarRate p n

theorem fourRate_nn : 0≤M.fourRate p n := by
  have a:=M.AC_pos
  have y:=M.AT_pos
  have c:=M.B_nonneg p
  have u:=M.ht
  have q:=high_nn
  unfold fourRate scalarRate
  positivity

theorem fourCover_m : Measurable (M.fourCover p hp h n) :=
  (M.depthCover_m n).add (M.deepScalar_m p hp h _)

theorem photon_bill (hn:peak p≤(2:ℝ)^n) :
    (∫⁻ z,M.fourCover p hp h n z ∂photonLaw)≤ENNReal.ofReal (M.fourRate p n) := by
  unfold fourCover
  rw [lintegral_add_left (M.depthCover_m n)]
  refine (add_le_add (M.depth_integral n) (M.scalar_estimate p hp h n hn)).trans_eq ?_
  have a:=M.AT_pos
  have b:=M.AC_pos
  have c:=M.B_nonneg p
  have u:=M.ht
  have q:=high_nn
  exact (ENNReal.ofReal_add (show 0≤((n:ℝ)+1)*(4*M.AT) from by positivity)
    (show 0≤M.scalarRate p n from by unfold scalarRate;positivity)).symm

end Model

end UV.OpticalMoment
