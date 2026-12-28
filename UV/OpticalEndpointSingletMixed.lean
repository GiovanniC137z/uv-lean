import UV.OpticalEndpointSingletEnds
import UV.OpticalEndpointSourceContact

/-! A mixed contact can have any ordered pattern of scalar and electromagnetic occurrences. Only the electromagnetic spatial marks differentiate the translated spin symbol. -/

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
variable {μ : ℝ} {n : ℕ} (h : 0<μ) (w : Bool)

def legTip : Option Tip→Tip
  | some d=>d
  | none=>.moving (M.movingScalar h) 0
def legScale (μ : ℝ) : Option Tip→ℂ
  | some _=>1
  | none=>↑(M.a*M.normScalar μ)
def legRead (μ : ℝ) (e : Bool) (p : M.Path) (t : ℝ) (z : Beam) : Option Tip→ℂ
  | some d=>M.physicalEnd w e p t z d
  | none=>(M.aperture p t:ℂ)*M.scalarRead μ e p t z

theorem scalar_degree : multiplicity (M.legTip h none)=0 := rfl

theorem scalar_leg (cal : M.E.α/2=M.E.γ) (e : Bool) (p : M.Path) (t : ℝ) (z : Beam)
    (d : Option Tip) :
    M.legRead w μ e p t z d=M.legScale μ d*M.physicalEnd w e p t z (M.legTip h d) := by
  cases d with
  | some a=>rw [legTip,legRead,legScale,one_mul]
  | none=>
    have a : M.aperture p t=M.a*M.pulse (p.val t) := by rw [aperture,width,pulse,cal]
    have u := M.strip_beam e p t z (.moving (M.movingScalar h) 0)
    simp only [multiplicity,pow_zero,one_mul] at u
    rw [legRead,legScale,legTip,physicalEnd,←u,lineFactor,
      show boundaryPower (.moving (M.movingScalar h) 0)=0 from rfl,pow_zero,one_mul,
      Complex.ofReal_mul,mul_assoc,M.scaled_end h,a,Complex.ofReal_mul,mul_assoc]

structure Mixed (n : ℕ) where
  ids : List (Fin n)
  kinds : Fin n→Option Tip

def mixedBundle (C : Mixed n) : Bundle n := ⟨C.ids,fun i=>M.legTip h (C.kinds i)⟩
def mixScale (μ : ℝ) (C : Mixed n) := (C.ids.map fun i=>M.legScale μ (C.kinds i)).prod
def mixedFields (μ : ℝ) (e : Bool) (C : Mixed n) (p : M.Path) (t : ℝ) (z : Modes4 n) :=
  (C.ids.map fun i=>M.legRead w μ e p t (z i) (C.kinds i)).prod

theorem restore_mixed (cal : M.E.α/2=M.E.γ) (e : Bool) (C : Mixed n) (p : M.Path) (t : ℝ)
    (z : Modes4 n) :
    M.mixedFields w μ e C p t z=M.mixScale μ C*M.boundaryFields w e (M.mixedBundle h C) p t z := by
  rcases C with ⟨l,b⟩
  simp only [mixedFields,mixScale,boundaryFields,mixedBundle]
  induction l with
  | nil=>simp
  | cons i l ih=>
    simp only [List.map_cons,List.prod_cons,ih]
    rw [M.scalar_leg h w cal,mul_mul_mul_comm]

end Model

end UV.OpticalMoment
