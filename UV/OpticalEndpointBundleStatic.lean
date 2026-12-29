import UV.OpticalEndpointBundlePeriod
import UV.OpticalEndpointBundleGlued

/-! Stationary bundle data. Time dependence of this background comes from the common polar path. The estimates for insertions allow arbitrary bounded multipliers, while this reflection argument uses time-independent ones. -/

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

def LiftData.rotated {M:Model} {n:ℕ} (B:M.LiftData n) (l:ℤ) : M.LiftData n where
  F u t x y k:=M.shift l u.1 t*B.F u t x y k
  C:=B.C
  nn:=B.nn
  m k:=((M.shift_m l).comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul (B.m k)
  base u:=by
    refine ⟨B.nn,fun k=>?_,fun t x y k=>?_⟩
    · exact (((M.shift_c l u.1).measurable.comp measurable_fst).mul ((B.base u).m k))
    rw [norm_mul,M.shift_unit,one_mul]
    exact (B.base u).bound ..

structure Static where
  P:Parallel
  L:ℝ
  D:Intertwiner
  fixed:∀ ij t s x y k,D.map ij t x y k=D.map ij s x y k
  l:ℤ

def passThrough : Intertwiner where
  map ij _ x y _:=if ij=(x.2,y.2) then 1 else 0
  m ij _:=Measurable.ite (measurableSet_eq_fun measurable_const
    (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)) measurable_const measurable_const
  C:=1
  nn:=zero_le_one
  bd _ _ _ _ _:=by split <;> simp

theorem pass_apply (F:SpinLift) : passThrough.apply F=F := by
  funext t x y k
  simp [Intertwiner.apply,passThrough,ite_mul]

def fluxSector (P:Parallel) (L:ℝ) (l:ℤ:=0) : Static:=⟨P,L,passThrough,fun _ _ _ _ _ _=>rfl,l⟩

variable (S:Static)
def baseData (n:ℕ) := ((M.referenceData n S.P S.L).mix S.D).rotated S.l

theorem flux_sector_lift {n:ℕ} (P:Parallel) (L:ℝ) (l:ℤ) (u:M.Trial n) (t:ℝ) (x y:Mesh) (k:LiftIndex) :
    (M.baseData (fluxSector P L l) n).F u t x y k=
      M.shift l u.1 t*M.magneticHop u.1.1 P (Rotor.bias L u.2.1) t x y k := by
  simp only [baseData,fluxSector,LiftData.rotated,LiftData.mix,pass_apply,referenceData]

def baseTrial (q:M.History) (w:Rotor.Cell) : M.Trial 0 := (q,w,Fin.elim0)
def fieldLift (q:M.History) (w:Rotor.Cell) := (M.baseData S 0).F (M.baseTrial q w)

def flatEntry (q:M.History) (w:Rotor.Cell) : Entry Mesh :=
  if h:M.inside q.1 then ((M.baseData S 0).base (M.baseTrial q w)).unmarked.entry h
  else unusedEntry

theorem flat_read (q:M.History) (w:Rotor.Cell) (h:M.inside q.1) :
    (M.flatEntry S q w).hop=M.periodize (M.fieldLift S q w) := by
  rw [flatEntry,dif_pos h];rfl

theorem flat_actual {n:ℕ} (u:M.Trial n) (h:M.ready u) :
    (M.baseData S n).bare.entry u=M.flatEntry S u.1 u.2.1 := by
  rw [LiftSeries.entry_read _ _ h,flatEntry,dif_pos h.1]

end Model

end UV.OpticalMoment
