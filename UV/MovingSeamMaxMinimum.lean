import UV.MovingSeamMaxNegative

/-! All positive moments of the inverse of the actual path minimum, hence every fixed positive moment of the supremum of an inverse radius power. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
variable {b ν d : ℝ} {N : ℕ}

theorem inverse_maximum (hd : 0 < d) :
    MemLp (fun p : M.Path => Gap.least p ^ (-d)) 2 (f.charged M.ht) := by
  have h := (inverse_oscillation f M hd).add (inverse_start f M hd).norm
  refine h.mono' (Gap.least_c.measurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [(unitPhase M.T).attained f M (inverse_reg d)
    (inverse_derivative d)] with p hp
  obtain ⟨t,ht,he,_⟩ := Gap.least_attained M.ht p
  have hb := hp.1 0 (left_mem_Icc.mpr M.ht.le) t ht
  simp only [CWeight.integral,unitPhase,pathValue,zero_mul,one_mul,
    intervalIntegral.integral_zero,sub_zero,←Complex.ofReal_sub,Complex.norm_real] at hb
  change ‖Gap.least p^(-d)‖ ≤ _ + ‖p.val 0 ^ (-d)‖
  rw [he]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hb le_rfl)

theorem peak_moments (hd : 0 < d) :
    Integrable (fun p : M.Path => Gap.peak p ^ d) (f.charged M.ht) := by
  have h := inverse_maximum f M (half_pos hd)
  refine ((memLp_two_iff_integrable_sq_norm h.1).mp h).congr ?_
  exact ae_of_all _ fun p => by
    have hp := Gap.least_pos M.ht p
    dsimp only
    rw [Real.norm_eq_abs,sq_abs,←Real.rpow_two,←Real.rpow_mul hp.le,
      show -(d/2)*2 = -d by ring,Real.rpow_neg hp.le,Gap.peak,Real.inv_rpow hp.le]

theorem inverse_supremum (hd : 0 < d) (hs : 0 < s) :
    Integrable (fun p : M.Path =>
      (sSup ((fun t => (p.val t)^(-d)) '' Icc (0:ℝ) M.T))^s) (f.charged M.ht) := by
  refine (peak_moments f M (mul_pos hd hs)).congr ?_
  refine ae_of_all _ fun p => ?_
  obtain ⟨t,ht,he,hl⟩ := Gap.least_attained M.ht p
  have h : sSup ((fun r => (p.val r)^(-d)) '' Icc (0:ℝ) M.T) = (p.val t)^(-d) := by
    refine IsGreatest.csSup_eq ⟨⟨t,ht,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact Real.rpow_le_rpow_of_nonpos (p.property _ ht) (hl _ hu) (neg_nonpos.mpr hd.le)
  dsimp only
  rw [h,Real.rpow_mul (Gap.peak_pos M.ht p).le,Gap.peak,he,Real.inv_rpow (p.property _ ht).le,
    Real.rpow_neg (p.property _ ht).le]

end UV.MovingChargedDepth.Maximal
