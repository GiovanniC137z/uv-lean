import UV.RelativisticFlightHeatEnds

/-! A scalar or spin component of a charged Wilson heat contact, with independent chord fractions, arbitrary angular shift and the routed carrier momentum. The transverse directions are unit vectors in the fixed sector plane. -/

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
open UV.FixedShell
variable {d:ℕ}

structure HeatHop (n:ℕ) where
  channel:M.HeatChannel
  angular:ℤ
  order:ℕ
  marks:Fin order→M.FlightEnd n
  magnetic:∀ j,(marks j).magnetic=true
  unit:∀ j k,‖(marks j).e k‖=1

namespace HeatHop
variable {M} (A:M.HeatHop n)
abbrev Fractions:=Fin A.order→ℝ
abbrev draw:=twoBandPathFractions A.order
def list:=List.ofFn A.marks
def paid:=M.hopTicket A.list
def cost:=A.channel.jetCost A.order
theorem cost_nn:0≤A.cost:=A.channel.jet_nn A.order
def polar (y:Fin A.order→Site):Directions A.order:=fun j=>⟨(A.marks j).e (y j),A.unit j _⟩
def lookup (z:Modes Photon n) (j:Fin A.order):=(z (A.marks j).i).1
def delta (z:Modes Photon n) (v:A.Fractions):=∑ j,v j • (A.marks j).shift z
def raw (q:M.History) (z:Modes Photon n) (t:ℝ) (x:S) (v:A.Fractions):=
  M.shift A.angular q t*A.channel.derivative (q.1.val t) (A.polar (A.lookup z)) (x+A.delta z v)*
    M.atHops A.list q.1 t z

theorem raw_eq (q:M.History) (z:Modes Photon n) (t:ℝ) (x:S) (v:A.Fractions):
    A.raw q z t x v=M.shift A.angular q t*
      A.channel.reduced (q.1.val t) (A.polar (A.lookup z)) (x+A.delta z v)*
      ((M.pulse (q.1.val t):ℂ)^A.list.length*M.atHops A.list q.1 t z):=by
  rw [raw,A.channel.exact_factor,show A.list.length=A.order from List.length_ofFn];ring

theorem raw_bound (q:M.History) (z:Modes Photon n) (hq:M.inside q.1) (w:Gap.envelope q.1≠⊤)
    {t:ℝ} (ht:t∈Icc 0 M.T) (x:S) (v:A.Fractions):
    ‖A.raw q z t x v‖≤A.cost*M.envelope (q.1.val t) (x+A.delta z v)*M.amount q.1 hq w z A.paid:=by
  rw [A.raw_eq,norm_mul,norm_mul,M.shift_unit,one_mul]
  exact mul_le_mul (A.channel.jet_bound (q.1.property _ ht) _ _) (M.atHops_pay A.list q.1 hq w ht z)
    (norm_nonneg _) (mul_nonneg A.cost_nn (M.envelope_nn ..))

variable {Y:Type} [MeasurableSpace Y] {q:Y→M.History} {z:Y→Modes Photon n}
    {t:Y→ℝ} {x:Y→S} {v:Y→A.Fractions}

theorem delta_m (b:Measurable z) (r:Measurable v):
    Measurable (fun y=>A.delta (z y) (v y)):=by
  exact Finset.measurable_fun_sum _ fun j _=>
    ((measurable_pi_apply j).comp r).smul ((A.marks j).shift_m b)

theorem raw_m (a:Measurable q) (b:Measurable z) (h:Measurable t) (k:Measurable x)
    (r:Measurable v):Measurable (fun y=>A.raw (q y) (z y) (t y) (x y) (v y)):=by
  have e:Measurable (fun y=>A.lookup (z y)):=measurable_pi_lambda _ fun j=>
    ((measurable_pi_apply (A.marks j).i).comp b).fst
  have g:=M.eval_m a.fst h
  simp_rw [A.raw_eq]
  exact (((M.shift_m A.angular).comp (a.prodMk h)).mul
    (A.channel.reduced_m A.polar g (k.add (A.delta_m b r)) e)).mul
    (((Complex.continuous_ofReal.measurable.comp
      (M.pulse_cont.measurable.comp g)).pow_const _).mul (M.atHops_m _ a.fst h b))

end HeatHop

end Model

end UV.OpticalMoment
