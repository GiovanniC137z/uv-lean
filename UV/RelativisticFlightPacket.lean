import UV.RelativisticFlightVariance
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Joint measurability on the canonical stream. The value of a divergent series is zero, and convergence on the required full-measure sets is a separate conclusion. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {W E:Type} [MeasurableSpace W] {P:Measure W}
variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E]

theorem series_m {g:ℕ→W→E} (h:∀ n,Measurable (g n)):
    Measurable (fun w=>∑' n,g n w):=by
  let f:=fun (D:Finset ℕ) w=>∑ i∈D,g i w
  have m:∀ D,Measurable (f D):=fun D=>Finset.measurable_sum D fun i _=>h i
  have s:MeasurableSet {w|Summable fun i=>g i w}:=measurableSet_exists_tendsto (l:=atTop) m
  have e:(fun w=>∑' n,g n w)={w|Summable fun i=>g i w}.indicator
      (fun w=>limUnder atTop (fun D=>f D w)):=by
    funext w
    by_cases a:Summable fun i=>g i w
    · rw [indicator_of_mem (show w∈{w|Summable fun i=>g i w} from a)]
      exact a.hasSum.limUnder_eq.symm
    rw [indicator_of_notMem (show w∉{w|Summable fun i=>g i w} from a),tsum_eq_zero_of_not_summable a]
  rw [e]
  exact (StronglyMeasurable.limUnder (l:=atTop) (fun D=>(m D).stronglyMeasurable)).measurable.indicator s

variable {A:Type} [MeasurableSpace A]

omit [CompleteSpace E] in
theorem segment_joint {v:W→Slot→Stream A→E} {env:W→Stream A} (h:Measurable env)
    (m:∀ j,Measurable (fun w=>v w j (env w))) (s:ℕ):
    Measurable (fun w=>segment (v w) s (env w)):=by
  have e:Measurable (fun w:W=> ((fun i=>v w (s,i) (env w)),(env w s).2)):=
    Measurable.prodMk (measurable_pi_lambda _ fun i=>m _) ((measurable_pi_apply s).comp h).snd
  exact (Config.total_m (g:=id) measurable_id).comp e

theorem packet_joint {v:W→Slot→Stream A→E} {env:W→Stream A} (h:Measurable env)
    (m:∀ j,Measurable (fun w=>v w j (env w))):
    Measurable (fun w=>packet (v w) (env w)):=series_m (segment_joint (v:=v) h m)


end UV.Flight
