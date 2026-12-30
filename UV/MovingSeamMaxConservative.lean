import UV.MovingSeamMaxBarrier

/-! The charged continuous path cannot reach the outer Dirichlet endpoint on any finite slab. This is a pathwise almost sure assertion over all times. -/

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

local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

theorem slope_moment :
    Tendsto (fun n => moment f.marginalLaw (wallSlope n) 2) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := wave_linear
  have h := (barrier_mean radialMeasure radial_in).const_mul (2*(C*f.C)^2)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => moment_nn ..) ?_
  intro n
  dsimp only
  rw [moment,charged_marginal,wave_integral,←integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ (fun _ => mul_nonneg (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))))
      (((test_small (barrier n).H).integrable _).const_mul _) ?_
  filter_upwards [radial_in] with r hr
  exact slope_bound f n hc hr

theorem wall_vanish :
    Tendsto (fun n => initialBudget f M (barrier n).H.f (wallSlope n) 2) atTop (𝓝 0) := by
  have h := ((slope_moment f).const_mul (prefixConstant 2 * (√M.T)^(2:ℝ))).add (barrier_moment f)
  simpa only [initialBudget,mul_zero,add_zero] using h.const_mul ((2:ℝ)^(2:ℝ))

theorem wall_avoidance :
    ∀ᵐ p ∂f.charged M.ht, ∀ t ∈ Icc (0:ℝ) M.T, p.val t < 1 := by
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  have ht := ENNReal.tendsto_ofReal (wall_vanish f M)
  rw [ENNReal.ofReal_zero] at ht
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  have hu := spatial f M (barrier n) le_rfl (barrier_c n) (slope_small n) (exp_agrees _ _)
  have hm := ((spaceMax_m M (barrier_c n)).pow_const (2:ℝ)).ennreal_ofReal
  have he := mul_meas_ge_le_lintegral (μ:=f.charged M.ht) hm 1
  rw [one_mul] at he
  refine le_trans (measure_mono ?_) (he.trans hu)
  intro p hp
  change ¬∀ t ∈ Icc (0:ℝ) M.T, p.val t < 1 at hp
  push Not at hp
  obtain ⟨t,hs,hx⟩ := hp
  have hz : 1 ≤ spaceMax M (barrier n).H.f p := by
    have hy := height_ge (path_continuous M (barrier_c n) p) hs
    rw [pathValue,barrier_wall n hx,norm_one] at hy
    exact hy
  exact ENNReal.one_le_ofReal.mpr (Real.one_le_rpow hz (by norm_num))

theorem inside :
    ∀ᵐ p ∂f.charged M.ht, ∀ t ∈ Icc (0:ℝ) M.T, p.val t ∈ Ioo (0:ℝ) 1 := by
  filter_upwards [wall_avoidance f M] with p hp
  exact fun t ht => ⟨p.property t ht,hp t ht⟩

end UV.MovingChargedDepth.Maximal
