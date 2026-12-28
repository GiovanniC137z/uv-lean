import UV.OpticalEndpointRotorEnds
import UV.OpticalEndpointSingletContact

/-! Arbitrary simultaneous harmonic, Coulomb and transverse marks at a single hop. Restore all constants on each oriented contact before joining it to any other contact. -/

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
open UV.FixedShell Clifford CircleClock RadialCut
variable {V : ℝ} {n d : ℕ} {X : Type} [MeasurableSpace X] (hV : 0<V) (w : Bool)

def rotorTip : Option Tip→Tip
  | some a=>a
  | none=>M.harmonicTip hV
def rotorScale (V : ℝ) : Option Tip→ℂ
  | some _=>1
  | none=>↑(sqrt (M.T/V))
def rotorRead (V : ℝ) (e : Bool) (p : M.Path) (t : ℝ) (z : Beam) : Option Tip→ℂ
  | some a=>M.physicalEnd w e p t z a
  | none=>M.harmonicRead V e t z

theorem rotor_leg (e : Bool) (p : M.Path) (t : ℝ) (z : Beam) (k : Option Tip) :
    M.rotorRead w V e p t z k=M.rotorScale V k*M.physicalEnd w e p t z (M.rotorTip hV k) := by
  cases k with
  | some a=>rw [rotorTip,rotorScale,rotorRead,one_mul]
  | none=>exact (M.harmonic_restore hV w e p t z).symm

def rotorBundle (C : Mixed n) : Bundle n := ⟨C.ids,fun i=>M.rotorTip hV (C.kinds i)⟩
def rotorScaleList (V : ℝ) (C : Mixed n) := (C.ids.map fun i=>M.rotorScale V (C.kinds i)).prod
def rotorFields (V : ℝ) (e : Bool) (C : Mixed n) (p : M.Path) (t : ℝ) (z : Modes4 n) :=
  (C.ids.map fun i=>M.rotorRead w V e p t (z i) (C.kinds i)).prod

theorem restore_rotor (e : Bool) (C : Mixed n) (p : M.Path) (t : ℝ)
    (z : Modes4 n) :
    M.rotorFields w V e C p t z=M.rotorScaleList V C*M.boundaryFields w e (M.rotorBundle hV C) p t z := by
  rcases C with ⟨l,b⟩
  simp only [rotorFields,rotorScaleList,boundaryFields,rotorBundle]
  induction l with
  | nil=>simp
  | cons i l ih=>
    simp only [List.map_cons,List.prod_cons,ih]
    rw [M.rotor_leg hV w,mul_mul_mul_comm]

def rotorContact (V : ℝ) (s : M.Base X n→Spatial) (D : Chord (M.Base X n) d)
    (A B : Mixed n) (i j : Slot) (q : M.Point X ℝ n) :=
  let t:=q.2.1
  let p:=q.1.1
  let x:=M.momentum q.2.2+(s q.1+FixedShell.shift D q.1)
  spinEntry i j (mark (M.zoomSymbol M.spinSeed (p.val t)) (axis D q.1) x) *
    (M.rotorFields w V false A p t q.1.2.2*M.rotorFields w V true B p t q.1.2.2)

theorem rotor_vertex {s : M.Base X n→Spatial} (hs : Measurable s)
    (D : Chord (M.Base X n) d) (A B : Mixed n)
    (eq : d=degree (M.rotorBundle hV A)+degree (M.rotorBundle hV B)) (i j : Slot) :
    ∃ H : M.Vertex X n,M.unsplit (some H) (M.rotorBundle hV A) (M.rotorBundle hV B)=
      M.rotorContact w V s D A B i j := by
  obtain ⟨H,u⟩:=M.adjusted_vertex w hs D (M.rotorBundle hV A) (M.rotorBundle hV B) eq i j
  let c:=M.rotorScaleList V A*M.rotorScaleList V B
  refine ⟨M.amplify c H,funext fun q=>?_⟩
  have a : M.unsplit (some (M.amplify c H)) (M.rotorBundle hV A) (M.rotorBundle hV B) q=
      c*M.unsplit (some H) (M.rotorBundle hV A) (M.rotorBundle hV B) q:=mul_assoc ..
  rw [a,u]
  simp only [c,rotorContact,curvatureValue,M.restore_rotor hV w]
  ring

theorem serve_rotor (l : ℤ)
    {s : M.Base (Aug X) n→Spatial} (hs : Measurable s)
    (D : Chord (M.Base (Aug X) n) d) (A B : Mixed n)
    (eq : d=degree (M.rotorBundle hV A)+degree (M.rotorBundle hV B)) (i j : Slot) :
    M.Route (Aug X) n true A.ids B.ids M.slab
      (fun q=>M.shift l (M.shared q.1) q.2.1*M.rotorContact w V s D A B i j q) := by
  obtain ⟨H,b⟩:=M.rotor_vertex hV w hs D A B eq i j
  rw [←b]
  exact M.retained_twist l H (M.rotorBundle hV A) (M.rotorBundle hV B)

end Model

end UV.OpticalMoment
