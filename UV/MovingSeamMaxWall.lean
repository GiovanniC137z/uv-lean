import UV.MovingSeamMaxRadial

/-! Linear vanishing of the normalized neutral wave at the outer wall. Together with the bounded ground ratio this controls a family of exponential barriers. -/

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

open private UV.OpticalPairVolume.smooth_neutral_mode from UV.OpticalVolumeHeatLaw

theorem wave_linear :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioo (0:ℝ) 1, unitWave r ≤ C*(1-r) := by
  have h := UV.OpticalPairVolume.smooth_neutral_mode neutralFrequency
  have h' := (contDiff_infty_iff_deriv.mp h).2
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h'.continuous.continuousOn (s:=Icc (0:ℝ) 1))
  have hd : 0 ≤ D := (norm_nonneg _).trans (hD 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨D/baseScale,div_nonneg hd Gap.scale_pos.le, fun r hr => ?_⟩
  have d (x : ℝ) : HasDerivAt mode (deriv mode x) x :=
    (h.differentiable (by simp) x).hasDerivAt
  have hi := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (d t).hasDerivWithinAt) hD (Ioo_subset_Icc_self hr)
    (right_mem_Icc.mpr zero_le_one)
  have he : mode 1 = 0 := neutral_first_regular_mode.2.2.1
  rw [he,zero_sub,norm_neg,Real.norm_eq_abs,Real.norm_of_nonneg (sub_nonneg.mpr hr.2.le)] at hi
  rw [wave_read hr,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans hi) Gap.scale_pos.le

def barrier (n : ℕ) := exponential (n:ℝ) (-(n:ℝ))

theorem barrier_c (n : ℕ) : Continuous (barrier n).H.f := exp_cont _ _

theorem barrier_read (n : ℕ) (hr : r ∈ Ioo (0:ℝ) 1) :
    (barrier n).H.f r = exp (-((n:ℝ)*(1-r))) := by
  rw [(barrier n).read r hr]
  change exp ((n:ℝ)*r + -(n:ℝ)) = _
  congr 1
  ring

theorem barrier_wall (n : ℕ) (hr : 1 ≤ r) : (barrier n).H.f r = 1 := by
  have h : retract r = 1 := min_eq_left (hr.trans (le_max_right _ _))
  simp [barrier,exponential,positiveTest,restrictRadial,h]

theorem barrier_zero (hr : r ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n : ℕ => (barrier n).H.f r) atTop (𝓝 0) := by
  simp_rw [fun n => barrier_read n hr]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hr.2)))

theorem barrier_small (n : ℕ) (hr : r ∈ Ioo (0:ℝ) 1) : (barrier n).H.f r ≤ 1 := by
  rw [barrier_read n hr]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr.2.le)))

end UV.MovingChargedDepth.Maximal
