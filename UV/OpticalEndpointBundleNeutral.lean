import UV.OpticalEndpointBundleFlatBound
import UV.OpticalEndpointBundleObservable
import UV.OpticalEndpointCirclePreparation

/-! Average over the same initial holonomy cell as the marked numerators, with the radial ground-state factor and arbitrary complex vector preparations. -/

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


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

variable (S:Static)

open Rotor

abbrev neutralLaw := M.geometry.prod cube
def neutralForm (v u:State) (z:M.History × Cell) :=
  (M.decay:ℂ)*M.flatForm S z.2 v u z.1

theorem neutral_m (v u:State) : Measurable (M.neutralForm S v u) := by
  unfold neutralForm flatForm flatAmp
  exact measurable_const.mul (((M.entrance_m v).comp measurable_fst |>.mul
    (M.flatDet_m S)).mul ((state_m u).comp ((M.end_m M.T).comp measurable_fst)))

theorem neutral_eq {n:ℕ} {I:Type} [DecidableEq I] (b:M.CarrierBasis I)
    (v u:State) (z:M.Trial n) (h:M.ready z) :
    M.neutralForm S v u (z.1,z.2.1)=M.diagonalWeight v u z*
      (M.offTerms ((M.baseData S n).bare.entry z) M.meshLaw b).det := by
  simp only [M.flat_actual _ _ h,M.flat_basis,neutralForm,flatForm,flatAmp,entrance,if_true,
    diagonalWeight]
  ring

theorem neutral_bound :
    ∃ D:ℝ,0≤D ∧ ∀ v u:State, Integrable (M.neutralForm S v u) M.neutralLaw ∧
      (∫ q,‖M.neutralForm S v u q‖ ∂M.neutralLaw)≤‖v‖*(D*‖u‖) := by
  obtain ⟨D,h,b⟩:=M.roof_bound (M.T*M.fieldRate S)
  refine ⟨D,h,fun v u=>?_⟩
  let R:=M.roof v u (M.T*M.fieldRate S)
  have e:∀ᵐ q ∂M.neutralLaw, ‖M.neutralForm S v u q‖≤R q.1:=by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=cube)).ae M.good_geo] with z a
    rw [neutralForm,norm_mul,Complex.norm_real,Real.norm_of_nonneg M.decay_pos.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) M.decay_le).trans (M.flat_roof S _ v u _ a)
  have r:Integrable (fun q:M.History × Cell=>R q.1) M.neutralLaw:=(b v u).1.comp_fst cube
  have j:=r.mono' (M.neutral_m S v u).aestronglyMeasurable e
  refine ⟨j,(integral_mono_ae j.norm r e).trans ?_⟩
  rw [neutralLaw,integral_fun_fst R,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  exact (b v u).2

def neutralVacuum (d:Preparation) : Term where
  base:=ℕ × M.History × Cell
  μ:=Measure.count.prod M.neutralLaw
  val:=d.folded (M.neutralForm S)

theorem neutral_good (d:Preparation) : (M.neutralVacuum S d).good :=
  d.trace_bound (M.neutral_m S) (M.neutral_bound S)

end Model

end UV.OpticalMoment
