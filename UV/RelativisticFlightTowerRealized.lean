import UV.RelativisticFlightTowerShift

/-! The visit and chord integrals are honest Bochner integrals. At order zero the result is the very same spin matrix used in the dressed determinant. -/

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
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}
open UV.FixedShell

namespace Mark
variable {M} (A:Mark M n) (D:Hop)

variable (z:Modes Photon n) (t:ℝ) (x:S) (i j:State)

theorem height_int (v:A.Fractions):Integrable (fun r=>A.raw D z t r x v i j) visits:=by
  rw [visits,integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  have m:Measurable (fun r=>A.raw D z t r x v i j):=A.raw_m D (z:=fun _=>z)
    (t:=fun _=>t) (x:=fun _=>x) (v:=fun _=>v) (i:=fun _=>i) (j:=fun _=>j)
    measurable_const measurable_const measurable_id measurable_const measurable_const
    measurable_const measurable_const
  apply Integrable.of_bound (by fun_prop)
    ((A.fee D).due M (A.fee D).gain z*Grid.shell 4 (x+A.delta z v))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r h
  rw [ENNReal.toReal_ofReal (by positivity:0≤15*r^14)]
  exact A.weighted D z t x v i j (A.fee D).pos le_rfl h

theorem joint:Integrable (fun y:A.Fractions × ℝ=>A.raw D z t y.2 x y.1 i j)
    (A.draw.prod visits):=by
  have m:=A.raw_m D (z:=fun _=>z) (t:=fun _=>t) (x:=fun _=>x)
    (i:=fun _=>i) (j:=fun _=>j) measurable_const measurable_const measurable_snd
    measurable_const measurable_fst measurable_const measurable_const
  rw [integrable_prod_iff m.aestronglyMeasurable]
  refine ⟨.of_forall (A.height_int D z t x i j),?_⟩
  have g:StronglyMeasurable (fun v=>∫ r,‖A.raw D z t r x v i j‖ ∂visits):=
    m.norm.stronglyMeasurable.integral_prod_right'
  apply Integrable.of_bound g.aestronglyMeasurable ((A.fee D).due M (A.fee D).gain z)
  filter_upwards with v
  rw [Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
  exact (A.absolute D z t x v i j (A.fee D).pos le_rfl).trans
    (mul_le_of_le_one_right (Fee.paid ..) (Hop.shell_le _))

def blank (M:Model) (n:ℕ):Mark M n:=⟨0,Fin.elim0,fun j=>j.elim0,fun j=>j.elim0⟩

theorem blank_eq:(blank M n).avg D z t x i j=D.link x i j:=by
  have a:∀ v, (blank M n).mean D z t x v i j=D.link x i j:=by
    intro v
    unfold mean Hop.link
    congr 1
    funext r
    have b:(blank M n).polar ((blank M n).lookup z)=noAxis:=funext fun j=>Fin.elim0 j
    rw [raw,b]
    simp [blank,list,delta,hits]
  rw [avg]
  simp_rw [a]
  simp

end Mark

end Visits
end Tower
end Model
end UV.OpticalMoment
