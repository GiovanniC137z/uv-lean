import UV.RelativisticFlightSeaExit
import UV.RelativisticFlightSeaDirected

/-! Free marked flight from an endpoint with a definite spin label. Every incoming time is allowed, with independent exterior momenta and the actual measured interval of overlap. -/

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

namespace Transit
variable {M} (F:M.Transit n)
def column (p:M.Shot n) (s:ℝ) (i:Fin d):AllStrength.Sample (SpinTime d) where
  val x:=if M.ready p.1 ∧ x.2=i then F.value p x.1 s else 0
  m:=Measurable.ite ((MeasurableSet.const _).inter ((measurableSet_singleton i).preimage measurable_snd))
    (F.meas (z:=fun _=>p) (s:=fun _=>s) measurable_const measurable_fst measurable_const) measurable_const
  C:=if h:M.ready p.1 then M.tollOf F.fee p.1 h else 0
  nn:=by split;exact M.amount_nn ..;exact le_rfl
  b x:=by
    by_cases h:M.ready p.1
    · rw [dif_pos h]
      split
      · exact F.bound p h _ _
      rw [norm_zero];exact M.amount_nn ..
    simp [h]

def columnFee (d:ℕ):=F.fee.join (.fixed (√((M.filmLaw d).real univ)) (sqrt_nonneg _))
def inboundSlot (p:M.Shot n) (s:ℝ) (i:Fin d):M.film d:=(F.column p s i).vec (M.filmLaw d)

theorem inbound_m {s:M.Trial n→ℝ} (a:Measurable s) (i:Fin d):
    StronglyMeasurable (fun p=>F.inboundSlot p (s p.1) i):=by
  apply M.sample_strong (fun p=>F.column p (s p.1) i)
  exact Measurable.ite ((M.ready_m.preimage measurable_fst.fst).inter
    ((measurableSet_singleton i).preimage measurable_snd.snd))
    (F.meas measurable_fst measurable_snd.fst (a.comp measurable_fst.fst)) measurable_const

theorem column_bound (p:M.Shot n) (h:M.ready p.1) (s:ℝ) (i:Fin d):
    ‖F.inboundSlot p s i‖ₑ≤M.invoice (F.columnFee d) p.1 h:=by
  let μ:=M.filmLaw d
  let f:=F.column p s i
  rw [←ofReal_norm_eq_enorm,invoice,columnFee,M.amount_join,M.amount_fixed]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_pow_le_pow_left₀ (by decide: (2:ℕ)≠0) (mul_nonneg (M.amount_nn ..) (sqrt_nonneg _))
  rw [mul_pow,sq_sqrt measureReal_nonneg,norm_mass]
  refine (integral_mono_of_nonneg (.of_forall fun _=>sq_nonneg _)
    (integrable_const (M.tollOf F.fee p.1 h^2)) ?_).trans_eq ?_
  · filter_upwards [f.rep μ] with x e
    have v:=f.b x
    have r:f.C=M.tollOf F.fee p.1 h:=dif_pos h
    rw [r] at v
    change ‖f.vec μ x‖^2≤_
    rw [e];exact pow_le_pow_left₀ (norm_nonneg _) v _
  rw [integral_const,smul_eq_mul,mul_comm]
end Transit

end Model

end UV.OpticalMoment
