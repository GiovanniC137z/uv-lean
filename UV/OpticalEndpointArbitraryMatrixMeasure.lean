import UV.OpticalEndpointArbitraryLifts

/-! Joint measurability of the heat derivative, including both measured scalar endpoint phases of each transport. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator

variable {Ω:Type} [MeasurableSpace Ω] {p:Ω→M.Path} {A:Ω→Flux} {u:Ω→ℝ}
  (mp:Measurable p) (ma:flux_m A) (me:Measurable u)
include mp ma me

theorem matrixLift_m {t:Ω→ℝ} {x y:Ω→Mesh}
    (h:Measurable t) (a:Measurable x) (b:Measurable y) (k:LiftIndex) :
    Measurable (fun z=>M.matrixLift (p z) (A z) (u z) (t z) (x z) (y z) k) := by
  have l:Measurable (fun z=>M.lapseAt (p z) (t z)) :=
    measurable_const.mul (M.pulse_cont.measurable.comp (M.eval_m mp (M.clip_m.comp h)))
  have d:Measurable (fun z=>(A z).dose (t z,(x z).1,(y z).1) k):=
    (ma k).comp (measurable_id.prodMk (h.prodMk (a.fst.prodMk b.fst)))
  have m:Measurable (fun z=>M.oneImage (p z) (A z) (u z) (t z,(x z).1,(y z).1) k) := by
    unfold oneImage liftedDensity twoBandDisplacementDensity
    dsimp only
    fun_prop
  exact (M.weight_meas l ((b.fst.sub a.fst).add measurable_const) a.snd b.snd).mul m

theorem spatialStep_m {t:Ω→ℝ} {x y:Ω→Mesh}
    (h:Measurable t) (a:Measurable x) (b:Measurable y) :
    Measurable (fun z=>M.spatialStep (p z) (A z) (u z) (t z) (x z) (y z)) := by
  refine Measurable.ite ((M.cell_m.preimage a.fst).inter (M.cell_m.preimage b.fst)) ?_ measurable_const
  exact measurable_of_tendsto_metrizable' (atTop:Filter (Finset LiftIndex))
    (fun s=>Finset.measurable_sum s (fun k _=>M.matrixLift_m mp ma me h a b k))
    (tendsto_pi_nhds.mpr (fun z=>(M.matrixLift_sum (p z) (A z) (u z) (t z) (x z)
      (y z)).of_norm.hasSum))

end Model

end UV.OpticalMoment
