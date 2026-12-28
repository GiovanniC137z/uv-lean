import UV.OpticalEndpointHopHorizontal

/-! Only physical boundary radiation, Gauss ends and square-integrable tests are needed for the moving two-band theory. Each is covered uniformly before the charged carrier transform. -/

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
variable (M : Model false)
open Hopping
open Gap

def radiationPrice (p:M.Path) := 1+M.price M.lineCost p+M.scalarCharge p+M.spaceCharge p

def radiation (p:M.Path) := ENNReal.ofReal (M.radiationPrice p)

theorem radiation_covers (p:M.Path) : 1≤M.radiation p ∧ M.pay M.lineCost p≤M.radiation p ∧
    ENNReal.ofReal (M.scalarCharge p)≤M.radiation p ∧
    ENNReal.ofReal (M.spaceCharge p)≤M.radiation p := by
  have a:=M.price_nn M.lineCost p
  have b:=M.scalarCharge_nn p
  have c:=M.spaceCharge_nn p
  unfold radiation radiationPrice pay
  rw [←ENNReal.ofReal_one]
  refine ⟨?_,?_,?_,?_⟩ <;> apply ENNReal.ofReal_le_ofReal <;> linarith

def boundaryTip : Tip→Prop
  | .space | .gauss | .test _=>True
  | _=>False

def majorTip (p:M.Path) (h:Gap.envelope p≠⊤) (d:Tip) (z:Photon) :=
  match d with
  | .gauss=>M.scalarCover p h z
  | .space=>M.spaceCover p z
  | .test f=>‖f.f z‖ₑ^2
  | _=>0

theorem majorTip_m (p:M.Path) (h:Gap.envelope p≠⊤) (d:Tip) :
    Measurable (M.majorTip p h d) := by
  cases d with
  | gauss=>exact M.scalarCover_m p h
  | space=>exact M.spaceCover_m p
  | test f=>exact f.m.enorm.pow_const (2:ℕ)
  | _=>exact measurable_const

theorem majorTip_total {p:M.Path} (hi:M.inside p) (h:Gap.envelope p≠⊤) (d:Tip) :
    (∫⁻ z,M.majorTip p h d z ∂photonLaw)≤M.radiation p := by
  have a:=M.radiation_covers p
  cases d with
  | gauss=>exact (M.uniform_temporal p h).trans a.2.2.1
  | space=>exact (M.uniform_transverse hi).trans a.2.2.2
  | test f=>exact f.paid.trans a.1
  | _=>simp [majorTip]

def majorBeam (p:M.Path) (h:Gap.envelope p≠⊤) (d:Tip) (z:Beam) :=
  M.majorTip p h d z.1*ENNReal.ofReal (wall z.2^2)

theorem majorBeam_m (p:M.Path) (h:Gap.envelope p≠⊤) (d:Tip) :
    Measurable (M.majorBeam p h d) :=
  ((M.majorTip_m p h d).comp measurable_fst).mul
    ((wall_m.comp measurable_snd).pow_const (2:ℕ)).ennreal_ofReal

theorem majorBeam_total {p:M.Path} (hi:M.inside p) (h:Gap.envelope p≠⊤) (d:Tip) :
    (∫⁻ z,M.majorBeam p h d z ∂beamLaw)≤M.radiation p := by
  unfold majorBeam beamLaw
  rw [lintegral_prod_mul (M.majorTip_m p h d).aemeasurable
    (wall_m.pow_const (2:ℕ)).ennreal_ofReal.aemeasurable,wall_mass,mul_one]
  exact M.majorTip_total hi h d

theorem majorBeam_square {p:M.Path} (hi:M.inside p) (h:Gap.envelope p≠⊤) {d:Tip}
    (a:boundaryTip d) (e:Bool) {t:ℝ} (v:t∈Icc 0 M.T) (z:Beam) :
    ‖M.beamEnd e p t z d‖ₑ^2 ≤ M.majorBeam p h d z := by
  refine (M.beam_point e p t z d).trans ?_
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _),face_norm]
  cases d with
  | space=>rw [space_norm];exact mul_le_mul' (M.uniform_space hi z.1 v) le_rfl
  | gauss=>rw [gauss_norm];exact mul_le_mul' (M.uniform_scalar p h z.1 v) le_rfl
  | test f=>rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm];exact le_rfl
  | _=>exact False.elim a

end Model

end UV.OpticalMoment
