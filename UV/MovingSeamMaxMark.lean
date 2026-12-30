import UV.MovingSeamMaxJointDecay

/-! The moving electric-mark estimate with one constant uniform in spatial scale b and all real temporal frequencies. The same constant works for the instantaneous spatial maximum. -/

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

theorem joint_root (hs : 2 ≤ s) (N : ℕ) (hb : 0 ≤ b) (ν : ℝ) :
    MemLp (intervalMax M b ν) (ENNReal.ofReal s) (f.charged M.ht) ∧
    eLpNorm (intervalMax M b ν) (ENNReal.ofReal s) (f.charged M.ht) ≤
      ENNReal.ofReal ((combinedPrice f M s N)^s⁻¹ / ((1+|ν|)*(1+b)^N)) := by
  have h := joint f M hs N hb ν
  have h0 : 0 < s := by linarith
  have hn := ae_of_all (f.charged M.ht) (interval_nn M b ν)
  have hp := combinedPrice_nn f M hs N
  have hd := mul_nonneg (freqDecay_pos ν).le (spatialDecay_pos hb N).le
  have hc := mul_nonneg (Real.rpow_nonneg hd s) hp
  refine ⟨h.lp hc h0 hn (interval_m M b ν).aestronglyMeasurable,(h.root hc h0 hn).trans_eq ?_⟩
  rw [Real.mul_rpow (Real.rpow_nonneg hd _) hp,Real.rpow_rpow_inv hd h0.ne']
  unfold freqDecay spatialDecay
  rw [div_eq_mul_inv,mul_inv_rev]
  congr 1
  ring

theorem space_root (hs : 2 ≤ s) (N : ℕ) (hb : 0 ≤ b) :
    MemLp (spaceMax M (physicalMark b)) (ENNReal.ofReal s) (f.charged M.ht) ∧
    eLpNorm (spaceMax M (physicalMark b)) (ENNReal.ofReal s) (f.charged M.ht) ≤
      ENNReal.ofReal ((spacePrice f M s N)^s⁻¹ / (1+b)^N) := by
  have h := physical_spatial f M hs N hb
  have h0 : 0 < s := by linarith
  have hn := ae_of_all (f.charged M.ht) (spaceMax_nn M (physical_c b))
  have hp := spacePrice_nn f M hs N
  have hd := (spatialDecay_pos hb N).le
  have hc := mul_nonneg (Real.rpow_nonneg hd s) hp
  refine ⟨h.lp hc h0 hn (spaceMax_m M (physical_c b)).aestronglyMeasurable,
    (h.root hc h0 hn).trans_eq ?_⟩
  rw [Real.mul_rpow (Real.rpow_nonneg hd _) hp,Real.rpow_rpow_inv hd h0.ne',
    div_eq_mul_inv,spatialDecay,mul_comm]

theorem moving_mark (hs : 2 ≤ s) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 ≤ b →
      (MemLp (spaceMax M (physicalMark b)) (ENNReal.ofReal s) (f.charged M.ht) ∧
        eLpNorm (spaceMax M (physicalMark b)) (ENNReal.ofReal s) (f.charged M.ht) ≤
          ENNReal.ofReal (C / (1+b)^N)) ∧
      ∀ ν : ℝ, MemLp (intervalMax M b ν) (ENNReal.ofReal s) (f.charged M.ht) ∧
        eLpNorm (intervalMax M b ν) (ENNReal.ofReal s) (f.charged M.ht) ≤
          ENNReal.ofReal (C / ((1+|ν|)*(1+b)^N)) := by
  let C := max (1:ℝ) (max ((spacePrice f M s N)^s⁻¹) ((combinedPrice f M s N)^s⁻¹))
  refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun b hb => ?_⟩
  have h := space_root f M hs N hb
  refine ⟨⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)))⟩, fun ν => ?_⟩
  have h' := joint_root f M hs N hb ν
  exact ⟨h'.1,h'.2.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)))⟩

end UV.MovingChargedDepth.Maximal
