import UV.OpticalEndpointBundleTicket

/-! Measurable families of lifted entries. Flat holonomy is integrated once per graph with the same shift on every hop. The reference transport can be chosen separately on every magnetic bundle. -/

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
variable {n:ℕ}

def liftedFamily (F:M.Trial n→SpinLift):=∀ k,Measurable
  (fun z:M.Trial n × ℝ × Mesh × Mesh=>F z.1 z.2.1 z.2.2.1 z.2.2.2 k)

theorem liftedFamily.mul {M:Model} {F G:M.Trial n→SpinLift}
    (a:M.liftedFamily F) (c:M.liftedFamily G) :
    M.liftedFamily (fun u=>multiplyLift (F u) (G u)) := fun k=>(a k).mul (c k)

structure LiftData (n:ℕ) where
  F:M.Trial n→SpinLift
  C:ℝ
  nn:0≤C
  m:M.liftedFamily F
  base:∀ u,M.BaseLift u.1.1 C (F u)

def referenceData (n:ℕ) (P:Parallel) (L:ℝ) : M.LiftData n where
  F u:=M.magneticHop u.1.1 P (Rotor.bias L u.2.1)
  C:=1
  nn:=zero_le_one
  m:=by
    intro k
    have e:Measurable (fun z:Spatial × Spatial × Spatial=>M.bundleTwist z.1 z.2.1 z.2.2 k):=by
      unfold bundleTwist cord;fun_prop
    have w:Measurable (fun z:M.Trial n × ℝ × Mesh × Mesh=>(z.2.2.1.1,z.2.2.2.1)):=
      measurable_snd.snd.fst.fst.prodMk measurable_snd.snd.snd.fst
    exact (((P.m k).comp w).mul (e.comp (((Rotor.bias_m L).comp
      measurable_fst.snd.fst).prodMk w))).mul (M.matrixLift_m measurable_fst.fst.fst
        (constant_flux noField) measurable_const measurable_snd.fst measurable_snd.snd.fst
        measurable_snd.snd.snd k)
  base _:=M.magnetic_base ..

def LiftData.mix {M:Model} (B:M.LiftData n) (D:Intertwiner) : M.LiftData n where
  F u:=D.apply (B.F u)
  C:=D.cost*B.C
  nn:=mul_nonneg (mul_nonneg (Nat.cast_nonneg _) D.nn) B.nn
  m:=by
    intro k
    exact Finset.measurable_sum _ fun ij _=>((D.m ij k).comp measurable_snd).mul
      ((B.m k).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
        ((measurable_snd.snd.fst.fst.prodMk measurable_const).prodMk
        (measurable_snd.snd.snd.fst.prodMk measurable_const)))))
  base u:=(B.base u).mix D

variable (V:ℝ) (σ:Fin n→Polarization)
theorem string_meas (e:Bool) (l:List (Fin n)) :
    M.liftedFamily (fun u:M.Trial n=>M.string V u.1.1 σ u.2.2 e l) := by
  induction l with
  | nil=>exact fun k=>measurable_const
  | cons i l ih=>
    simp only [string]
    refine liftedFamily.mul ?_ ih
    intro k
    have c:Measurable (fun z:M.Trial n × ℝ × Mesh × Mesh=>
      M.electric V z.1.1.1 (z.2.1,z.2.2.1.1,z.2.2.2.1) k (z.1.2.2 i) (σ i)):=
      M.electric_m V measurable_fst.fst.fst (measurable_snd.fst.prodMk
        (measurable_snd.snd.fst.fst.prodMk measurable_snd.snd.snd.fst)) measurable_const
        ((measurable_pi_apply i).comp measurable_fst.snd.snd) _
    cases e
    · exact measurable_const.mul c
    · exact measurable_const.mul (Complex.continuous_conj.measurable.comp c)

end Model

end UV.OpticalMoment
