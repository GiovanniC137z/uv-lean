import UV.OpticalEndpointInfiniteRejoin

/-! Continuous spatial graph estimates including all internal carrier variables. Auxiliary segment parameters may have any finite total mass. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open Product Model UV.CommonSink CircleClock RadialCut
namespace Plan

variable {n m : ℕ} {G : CTPacketGraph (Fin n) m} (P : Plan G) (M : Model)
    {A Y : Type} [MeasurableSpace A] [MeasurableSpace Y] (a : Fin n→Bool)

variable (ρ : Measure A) [IsFiniteMeasure ρ] {ν : Measure Y} {l r : List (Fin n)}
    {F : (P.route M a A).Base × Y→ℂ}

theorem conditional (d : (P.route M a A).Diagram l r ν F) (u : exactList l) (v : exactList r) :
    M.controlled (P.law ρ ν) (P.graph M a F) := by
  obtain ⟨R,h⟩:=(P.route M a A).paired d u v
  let C := ∫ z,‖P.sample M z‖ ∂P.μ
  have c : 0≤C := integral_nonneg fun _=>norm_nonneg _
  refine ⟨P.graph_m M a d.1,(Power.const (C*ρ.real univ) (by positivity)).times R,?_⟩
  intro q hq
  rw [pay_times,pay_const,ENNReal.ofReal_mul c,Measure.real,ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
  have e : ENNReal.ofReal C=∫⁻ z,‖P.sample M z‖ₑ ∂P.μ :=
    ofReal_integral_norm_eq_lintegral_enorm (P.sample_int M)
  rw [e,mul_assoc,←lintegral_mul_const _ (P.sample_m M).enorm]
  refine (lintegral_prod_le _).trans (lintegral_mono fun z=>?_ )
  simp only [graph,enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top]
  apply mul_le_mul' le_rfl
  refine (lintegral_prod_le _).trans ?_
  rw [mul_comm,←lintegral_const]
  exact lintegral_mono fun b=>h _ hq (q.2,z,b)

theorem graph_joint (d : (P.route M a A).Diagram l r ν F) (u : exactList l) (v : exactList r) :
    ∃ C : ℝ,0≤C ∧ ∀ s t : NormalVector,
      let J := M.pairedNormal (P.graph M a F) (toStationary s) (toStationary t)
      Integrable J (M.geometry.prod (P.law ρ ν)) ∧
      (∫ q,‖J q‖ ∂M.geometry.prod (P.law ρ ν))≤‖s‖*(C*‖t‖) :=
  M.continuous_normal_graph (P.conditional M a ρ d u v)

end Plan

end ContinuousLoop

end UV.OpticalMoment
