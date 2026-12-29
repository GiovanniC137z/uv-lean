import UV.OpticalEndpointBundleFinite

/-! One finite envelope for every mode, for all times and for all three photon types. The removal of the constant scalar is preserved. -/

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


open Gap Magnetic
variable (V:ℝ) (p:M.Path) (hp:M.inside p) (h:Gap.envelope p≠⊤)

def rayMass (z:Photon):= M.fourCover p hp h (M.levelCount p) z+M.rotationCover V z
def rayBill:=M.lightCost p+M.rotationRate V
def ray (z:Photon):= sqrt (min (M.rayMass V p hp h z) (ENNReal.ofReal (M.localLimit V z^2))).toReal

theorem ray_nn (z:Photon) : 0≤M.ray V p hp h z := sqrt_nonneg _

theorem ray_mass_m : Measurable (M.rayMass V p hp h) :=
  (M.fourCover_m p hp h _).add (M.rotation_m V)

theorem ray_m : Measurable (M.ray V p hp h) :=
  ((M.ray_mass_m V p hp h).min ((M.localLimit_m V).pow_const (2:ℕ)).ennreal_ofReal).ennreal_toReal.sqrt

theorem ray_afford (v:0<V) : M.Affordable (M.rayBill V) :=
  M.light_afford.add (M.fixed_afford (by
    have a:=M.ht;have b:=high_nn;unfold rotationRate;positivity))

theorem ray_cost (v:0<V) :
    (∫⁻ z,ENNReal.ofReal (M.ray V p hp h z^2) ∂photonLaw)≤ENNReal.ofReal (M.rayBill V p) := by
  have a:=M.ht
  have b:=high_nn
  have d:0≤M.rotationRate V:=by unfold rotationRate;positivity
  have i:=(M.photon_bill p hp h _ (M.level_ge p))
  refine le_trans (b:=∫⁻ z,M.rayMass V p hp h z ∂photonLaw) (lintegral_mono fun z=>?_) ?_
  · rw [ray,Real.sq_sqrt ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le.trans (min_le_left _ _)
  unfold rayMass rayBill
  rw [lintegral_add_left (M.fourCover_m p hp h _),ENNReal.ofReal_add
    (M.light_afford.2.1 p) d]
  exact add_le_add i (M.rotation_cost V)

theorem ray_bounds (v:0<V) {t:ℝ} (a:t∈Icc 0 M.T) (z:Photon) :
    M.trans (p.val t) z≤M.ray V p hp h z ∧ M.coulomb p t z≤M.ray V p hp h z ∧
      ‖M.harmonic V 0 t z‖≤M.ray V p hp h z := by
  have e (x:ℝ) (d:0≤x) (l:x≤M.localLimit V z) (c:ENNReal.ofReal (x^2)≤M.rayMass V p hp h z) :
      x≤M.ray V p hp h z:=by
    have w:=(min_le_right (M.rayMass V p hp h z)
      (ENNReal.ofReal (M.localLimit V z^2))).trans_lt ENNReal.ofReal_lt_top
    apply le_of_sq_le_sq _ (M.ray_nn V p hp h z)
    rw [ray,Real.sq_sqrt ENNReal.toReal_nonneg,
      ←ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,ENNReal.ofReal_toReal w.ne]
    exact le_min c (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ d l 2))
  obtain ⟨x,y,r⟩:=M.localLimit_caps V p hp a z
  exact ⟨e _ (M.trans_nn _ _) x (((M.depth_cover p hp (M.level_ge p) a z).trans
    (le_add_right le_rfl)).trans (le_add_right le_rfl)),
    e _ (M.coulomb_nn ..) y (((M.deep_bound p hp h _ z a).trans (le_add_left le_rfl)).trans
      (le_add_right le_rfl)),e _ (norm_nonneg _) r
    ((M.rotation_bound v t z).trans (le_add_left le_rfl))⟩

end Model

end UV.OpticalMoment
