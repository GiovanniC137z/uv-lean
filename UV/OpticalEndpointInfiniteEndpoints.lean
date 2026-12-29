import UV.OpticalEndpointInfiniteDensity

/-! Restore the exact stationary angular and radial endpoint densities. The coefficient constant is independent of both complex L² states. The common physical path law is unchanged by widening the estimating power. -/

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


open ContinuousLoop

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {F : M.History × Y→ℂ}

def pairedNormal (F : M.History × Y→ℂ) (v w : State) (q : M.History × Y) :=
  conj (v (M.endAt 0 q.1))*w (M.endAt M.T q.1)*F q

theorem paired_normal_m (f : Measurable F) (v w : State) : Measurable (M.pairedNormal F v w) :=
  ((continuous_star.measurable.comp ((state_m v).comp ((M.end_m 0).comp measurable_fst))).mul
    ((state_m w).comp ((M.end_m M.T).comp measurable_fst))).mul f

theorem same_geometry : M.widened.geometry=M.geometry := rfl

theorem normal_l1 (f : M.controlled μ F) :
    ∃ D : ℝ,0≤D ∧ ∀ v w : State,
      (∫⁻ q,‖M.pairedNormal F v w q‖ₑ ∂M.geometry.prod μ)≤ENNReal.ofReal (‖v‖*(D*‖w‖)) := by
  obtain ⟨_,P,b⟩:=f
  obtain ⟨D,d,g⟩:=M.widened.total_cost P 0
  refine ⟨D,d,fun v w=>?_⟩
  rw [←M.same_geometry]
  refine (lintegral_prod_le _).trans ((lintegral_mono_ae ?_).trans (g v w))
  filter_upwards [M.widened.good_geo] with q hq
  have a := b q hq
  simp only [pairedNormal,enorm_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
  have c : ‖conj (v (M.endAt 0 q))‖ₑ=‖v (M.endAt 0 q)‖ₑ := by
    rw [←ofReal_norm_eq_enorm,Complex.norm_conj,ofReal_norm_eq_enorm]
  rw [c]
  have u : M.widened.toll P 0 q.1=M.widened.pay P q.1 := by
    simp [toll,allowance]
  rw [u]
  exact mul_le_mul' le_rfl a

theorem continuous_normal_graph (f : M.controlled μ F) :
    ∃ D : ℝ,0≤D ∧ ∀ v w : NormalVector,
      let G := M.pairedNormal F (toStationary v) (toStationary w)
      Integrable G (M.geometry.prod μ) ∧
        (∫ q,‖G q‖ ∂M.geometry.prod μ)≤‖v‖*(D*‖w‖) := by
  obtain ⟨D,d,g⟩:=M.normal_l1 f
  refine ⟨D,d,fun v w=>?_⟩
  have b:=g (toStationary v) (toStationary w)
  rw [normal_norm,normal_norm] at b
  have i : Integrable (M.pairedNormal F (toStationary v) (toStationary w)) (M.geometry.prod μ) :=
    ⟨(M.paired_normal_m f.1 _ _).aestronglyMeasurable,b.trans_lt ENNReal.ofReal_lt_top⟩
  rw [←ofReal_integral_norm_eq_lintegral_enorm i,ENNReal.ofReal_le_ofReal_iff (by positivity)] at b
  exact ⟨i,b⟩

end Model

end UV.OpticalMoment
