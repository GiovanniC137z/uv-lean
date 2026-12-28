import UV.OpticalEndpointUnsplit

/-! A single integration time for a local neutral interaction. There is no independent charged spatial trace at such a vertex. All incident lines, including a self-contraction, are kept. -/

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
variable {cal : Bool} (M : Model cal)
variable {X : Type} [MeasurableSpace X] {n : ℕ}

def meeting (V : ℝ→ℂ) (A B : Bundle n) (q : M.Point X ℝ n) :=
  V (q.1.1.val q.2.1)*(M.tips false A q.1.1 q.2.1 q.1.2.2*M.tips true B q.1.1 q.2.1 q.1.2.2)

theorem meeting_rule {V : ℝ→ℂ} (m : Measurable V) {C : ℝ} (hC : 0≤C)
    (cost : ∀ r∈Ioc (0:ℝ) 1,‖V r‖≤C*M.E.rate r)
    (A B : Bundle n) :
    M.Block false A.ids B.ids M.slab (M.meeting (X:=X) V A B) := by
  let P:=Power.const C hC
  refine ⟨?_,doublePrice P,?_⟩
  · exact (m.comp (M.eval_m measurable_fst.fst measurable_snd.fst)).mul
      ((M.tips_m measurable_fst.fst measurable_snd.fst measurable_fst.snd.snd false A).mul
        (M.tips_m measurable_fst.fst measurable_snd.fst measurable_fst.snd.snd true B))
  intro p hp x
  rw [M.doublePay]
  refine ⟨_,paid_visit (M.side false A p) (M.side true B p) (M.tariff_m P p)
    (M.tariff_cost P p) (M.side_small _ _ hp) (M.side_small _ _ hp),?_⟩
  intro z
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  unfold together tariff
  rw [show M.pay P p=ENNReal.ofReal C from M.pay_const p,←ENNReal.ofReal_mul hC]
  have v:=cost _ (M.inside_point hp (Ioc_subset_Icc_self ht))
  have h : spend false (fun _=>V (p.val t)) (ENNReal.ofReal (C*M.demand p t)) := by
    intro k
    rw [←ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal v
  exact spend_const h (M.tips false A p t z*M.tips true B p t z) (M.tips_bound A B p t z)

end Model

end UV.OpticalMoment
