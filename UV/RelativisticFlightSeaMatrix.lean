import UV.RelativisticFlightSeaEntry
import UV.OpticalEndpointBundleRates

/-! An entire sliding family of charged kernels, indexed by the retained trace momentum. The squared estimate is established before integration over the hop time or either spin label. -/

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

abbrev SpinTime (d:ℕ):=ℝ × Fin d
abbrev filmLaw (d:ℕ):=M.spaceTime (spinCount d)
abbrev Shot (n:ℕ):=M.Trial n × Site
abbrev tollOf (P:M.Ticket n) (u:M.Trial n) (h:M.ready u):=M.amount u.1.1 h.1 h.2 u.2.2 P
abbrev scene (d:ℕ):=M.film d→L[ℂ]M.film d
abbrev strip (d:ℕ):=Bounded (SpinTime d)

structure Ribbon (n d:ℕ) where
  fee:M.Ticket n
  kernel:M.Shot n→strip d
  m:Measurable (fun x:(M.Shot n × SpinTime d) × SpinTime d=>(kernel x.1.1).val x.1.2 x.2)
  pay:∀ u h,∀ (x:SpinTime d) (y:SpinTime d),y.1∈Ioc 0 M.T→∀ s:Finset Site,
    ∑ k∈s,‖(kernel (u,k)).val x y‖^2≤M.tollOf fee u h^2*M.demand u.1.1 y.1

def spinBill (d:ℕ) (p:M.Path):=M.B p*(spinCount d).real univ
theorem spin_paid (d:ℕ):M.Affordable (M.spinBill d):=
  M.B_afford.mul (M.fixed_afford measureReal_nonneg)
def volumeBill (d:ℕ) (p:M.Path):=M.spinBill d p*(M.filmLaw d).real univ
theorem volume_paid (d:ℕ):M.Affordable (M.volumeBill d):=
  (M.spin_paid d).mul (M.fixed_afford measureReal_nonneg)

namespace Ribbon
variable {M} (A:M.Ribbon n d)
def rowFee:=A.fee.join (.scale _ (M.spin_paid d).root)
def totalFee:=A.fee.join (.scale _ (M.volume_paid d).root)
def raw (z:M.Shot n):M.scene d:=operator (M.filmLaw d) (A.kernel z)
def out (z:M.Shot n) (x:SpinTime d):M.film d:=SlabKernel.row (M.filmLaw d) (A.kernel z) x

theorem raw_m:Action A.raw:=kernel_act (M.filmLaw d) (M.filmBasis d) A.kernel A.m
theorem out_m {Z:Type} [MeasurableSpace Z] {p:Z→M.Shot n} {x:Z→SpinTime d}
    (a:Measurable p) (b:Measurable x):StronglyMeasurable (fun z=>A.out (p z) (x z)):=by
  apply from_coordinates (M.filmBasis d)
  intro i
  simp_rw [←inner_conj_symm (x:=M.filmBasis d i),out,row_pair]
  have w:=A.m.comp (((a.prodMk b).comp measurable_fst).prodMk measurable_snd)
  exact Complex.continuous_conj.measurable.comp ((w.mul
    ((Lp.stronglyMeasurable _).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable)
end Ribbon

end Model

end UV.OpticalMoment
