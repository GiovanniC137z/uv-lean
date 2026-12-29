import UV.RelativisticFlightSeaMatrix
import Mathlib.Analysis.Convex.Integral

/-! Jensen on the independent chord fractions before the squared spatial estimate. The translated heat derivative is averaged with the original probability measure. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
namespace HeatHop
variable {M} (A:M.HeatHop n) (u:M.Trial n) (h:M.ready u)

def avg (t:ℝ) (x:S):=∫ v,A.raw u.1 u.2.2 t x v ∂A.draw
def localFee:= (Ticket.fixed A.cost A.cost_nn).join A.paid
def squareFee:=A.localFee.join (.fixed (√M.squareConstant) (sqrt_nonneg _))
theorem avg_m {Y:Type} [MeasurableSpace Y] {a:Y→M.Trial n} {t:Y→ℝ} {x:Y→S}
    (g:Measurable a) (b:Measurable t) (c:Measurable x):
    Measurable (fun y=>A.avg (a y) (t y) (x y)):=
  (A.raw_m (g.fst.comp measurable_fst) (g.snd.snd.comp measurable_fst)
    (b.comp measurable_fst) (c.comp measurable_fst)
    measurable_snd).stronglyMeasurable.integral_prod_right'.measurable

variable {t:ℝ} (b:t∈Icc 0 M.T)
include h b
theorem uniform (x:S) (v:A.Fractions):
    ‖A.raw u.1 u.2.2 t x v‖≤M.tollOf A.localFee u h*M.demand u.1.1 t:=by
  refine (A.raw_bound _ _ h.1 h.2 b _ _).trans ?_
  rw [tollOf,localFee,M.amount_join,M.amount_fixed,mul_right_comm]
  exact mul_le_mul_of_nonneg_left ((M.local_bound ..).trans (M.loss_le (M.inside_point h.1 b)))
    (mul_nonneg A.cost_nn (M.amount_nn ..))

theorem avg_bound (x:S):‖A.avg u t x‖≤M.tollOf A.localFee u h*M.demand u.1.1 t:=by
  simpa [avg] using norm_integral_le_of_norm_le_const (μ:=A.draw)
    (f:=A.raw u.1 u.2.2 t x) (.of_forall (A.uniform u h b x))

theorem raw_int (x:S) (l:ℕ):
    Integrable (fun v=>‖A.raw u.1 u.2.2 t x v‖^l) A.draw:=by
  have a:Measurable (A.raw u.1 u.2.2 t x):=
    A.raw_m (q:=fun _=>u.1) (z:=fun _=>u.2.2) (t:=fun _=>t) (x:=fun _=>x)
      measurable_const measurable_const measurable_const measurable_const measurable_id
  apply Integrable.of_bound (a.norm.pow_const _).aestronglyMeasurable
    ((M.tollOf A.localFee u h*M.demand u.1.1 t)^l)
  exact .of_forall fun v=>by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.uniform u h b _ _) _

theorem avg_sq (x:S):
    ‖A.avg u t x‖^2≤∫ v,‖A.raw u.1 u.2.2 t x v‖^2 ∂A.draw:=by
  have j:=A.raw_int u h b x 1
  simp only [pow_one] at j
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm (μ:=A.draw)
    (A.raw u.1 u.2.2 t x)) 2).trans ?_
  exact (convexOn_pow 2).map_integral_le (continuous_id.pow 2).continuousOn isClosed_Ici
    (.of_forall fun _=>norm_nonneg _) j (A.raw_int u h b x 2)
end HeatHop

end Model

end UV.OpticalMoment
