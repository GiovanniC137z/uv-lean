import UV.RelativisticFlightTowerHeatSignal
import UV.RelativisticFlightTowerIdentity

/-! A marked pair visit integrates the actual Fréchet derivative, two normal transfers, the character and the full list of Fourier readouts at one common height. -/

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

structure Mark (M:Model) (n:ℕ) where
  degree:ℕ
  endAt:Fin degree→M.FlightEnd n
  transverse:∀ j,(endAt j).magnetic=true
  unit:∀ j k,‖(endAt j).e k‖=1

namespace Mark
variable {M} (A:Mark M n) (D:Hop)
abbrev Fractions:=Fin A.degree→ℝ
abbrev draw:=twoBandPathFractions A.degree
def list:=List.ofFn A.endAt
def lookup (z:Modes Photon n) (j:Fin A.degree):=(z (A.endAt j).i).1
def polar (y:Fin A.degree→Site):Directions A.degree:=fun j=>⟨(A.endAt j).e (y j),A.unit j _⟩
def delta (z:Modes Photon n) (v:A.Fractions):=∑ j,v j • (A.endAt j).shift z
def raw (z:Modes Photon n) (t r:ℝ) (x:S) (v:A.Fractions) (i j:State):=
  D.piece r (A.polar (A.lookup z)) (x+A.delta z v) i j*
    ((r:ℂ)^A.degree*hits M A.list t r z)

theorem measured (z:Modes Photon n) (t r:ℝ) (x:S) (v:A.Fractions) (i j:State):
    (D.C.w i:ℂ)*((D.C.w j:ℂ)*A.raw D z t r x v i j)=
      D.C.character D.l r i.1 j.1 • D.spin i.2 j.2
        (FixedShell.mark (base D.g r) (A.polar (A.lookup z)) (x+A.delta z v))*hits M A.list t r z:=by
  have a:(D.C.w i:ℂ)≠0:=by exact_mod_cast (D.C.w_pos i).ne'
  have b:(D.C.w j:ℂ)≠0:=by exact_mod_cast (D.C.w_pos j).ne'
  simp only [raw,Hop.piece,use_jet,map_smul,Complex.real_smul,Collar.coeff,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp

def fee:Fee n:=(Fee.mk (D.price A.degree) (D.price_nn _) [] [] (gain A.degree)
  (gain_pos A.degree)).join (visitsBill M A.list)

theorem charged (z:Modes Photon n) (a:ℝ):
    (A.fee D).due M a z=D.price A.degree*(visitsBill M A.list).due M a z:=by
  rw [fee,Fee.combine]
  simp [Fee.due,Fee.subtotal]

theorem degree_ok {a:ℝ} (u:0<a) (b:a≤(A.fee D).gain):
    a≤1 ∧ a*A.degree≤1:=by
  have y:=gain_le (q:=A.degree) u (Fee.both b).1
  refine ⟨y.1,?_⟩
  push_cast at y
  nlinarith [mul_nonneg u.le (Nat.cast_nonneg A.degree : (0:ℝ)≤A.degree)]
end Mark

end Visits
end Tower
end Model
end UV.OpticalMoment
