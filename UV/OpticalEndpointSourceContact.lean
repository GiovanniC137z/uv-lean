import UV.OpticalEndpointSourceBundle

/-! For every Wilson derivative order the changed boundary action gives an admissible translated vertex at the actual angular time. It keeps the same spatial envelope and derivative degree. -/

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
open CircleClock RadialCut
open UV.FixedShell Clifford
variable {X : Type} [MeasurableSpace X] {n d : ℕ} (w : Bool)

def adjusted (A B : Bundle n) (H : M.Vertex X n) : M.Vertex X n where
  value q:=(M.bundleWeight w A q.1.2.2*M.bundleWeight w B q.1.2.2)*H.value q
  m:=(((M.bundle_m w A).comp measurable_fst.snd.snd).mul
    ((M.bundle_m w B).comp measurable_fst.snd.snd)).mul H.m
  shift:=H.shift
  c:=H.c
  nn:=H.nn
  spatial q t h k:=by
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (M.bundle_le w A _)
      (norm_nonneg _) (M.bundle_le w B _))).trans (H.spatial q t h k)

def curvatureValue (s : M.Base X n→Spatial) (D : Chord (M.Base X n) d) (A B : Bundle n)
    (i j : Slot) (q : M.Point X ℝ n) :=
  let t:=q.2.1
  let p:=q.1.1
  let x:=M.momentum q.2.2+(s q.1+FixedShell.shift D q.1)
  spinEntry i j (mark (M.zoomSymbol M.spinSeed (p.val t)) (axis D q.1) x) *
    (M.boundaryFields w false A p t q.1.2.2*M.boundaryFields w true B p t q.1.2.2)

theorem adjusted_vertex {s : M.Base X n→Spatial} (hs : Measurable s) (D : Chord (M.Base X n) d)
    (A B : Bundle n) (eq : d=degree A+degree B) (i j : Slot) :
    ∃ H : M.Vertex X n,M.unsplit (some H) A B=M.curvatureValue w s D A B i j := by
  obtain ⟨H,h⟩:=M.spin_rule hs D A B eq i j
  refine ⟨M.adjusted w A B H,funext fun q=>?_⟩
  have a : M.unsplit (some (M.adjusted w A B H)) A B q=
      (M.bundleWeight w A q.1.2.2*M.bundleWeight w B q.1.2.2)*M.unsplit (some H) A B q :=
    mul_assoc ..
  rw [a,h]
  simp only [wilsonValue,curvatureValue,M.boundary_fields]
  ring

theorem charged_contact (l : ℤ) {s : M.Base (Aug X) n→Spatial} (hs : Measurable s)
    (D : Chord (M.Base (Aug X) n) d) (A B : Bundle n) (eq : d=degree A+degree B) (i j : Slot) :
    M.Route (Aug X) n true A.ids B.ids M.slab
      (fun q=>M.shift l (M.shared q.1) q.2.1*M.curvatureValue w s D A B i j q) := by
  obtain ⟨H,h⟩:=M.adjusted_vertex w hs D A B eq i j
  rw [←h]
  exact M.retained_twist l H A B

end Model

end UV.OpticalMoment
