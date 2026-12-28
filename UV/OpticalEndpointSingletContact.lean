import UV.OpticalEndpointSingletMixed

/-! The mixed charged vertex is the actual Wilson derivative at a translated argument. Its scalar normalizations multiply by a constant independent of the sampled geometry. -/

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
variable {X : Type} [MeasurableSpace X] {n d : ℕ}

def amplify (c : ℂ) (H : M.Vertex X n) : M.Vertex X n where
  value q:=c*H.value q
  m:=measurable_const.mul H.m
  shift:=H.shift
  c:=‖c‖*H.c
  nn:=mul_nonneg (norm_nonneg _) H.nn
  spatial q t ht k:=by
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (H.spatial q t ht k) (norm_nonneg _)

variable {μ : ℝ} (h : 0<μ) (w : Bool)

def mixedContact (μ : ℝ) (s : M.Base X n→Spatial) (D : Chord (M.Base X n) d)
    (A B : Mixed n) (i j : Slot) (q : M.Point X ℝ n) :=
  let t:=q.2.1
  let p:=q.1.1
  let x:=M.momentum q.2.2+(s q.1+FixedShell.shift D q.1)
  spinEntry i j (mark (M.zoomSymbol M.spinSeed (p.val t)) (axis D q.1) x) *
    (M.mixedFields w μ false A p t q.1.2.2*M.mixedFields w μ true B p t q.1.2.2)

theorem mixed_vertex (cal : M.E.α/2=M.E.γ) {s : M.Base X n→Spatial} (hs : Measurable s)
    (D : Chord (M.Base X n) d) (A B : Mixed n)
    (eq : d=degree (M.mixedBundle h A)+degree (M.mixedBundle h B)) (i j : Slot) :
    ∃ H : M.Vertex X n,M.unsplit (some H) (M.mixedBundle h A) (M.mixedBundle h B)=
      M.mixedContact w μ s D A B i j := by
  obtain ⟨H,u⟩:=M.adjusted_vertex w hs D (M.mixedBundle h A) (M.mixedBundle h B) eq i j
  let c:=M.mixScale μ A*M.mixScale μ B
  refine ⟨M.amplify c H,funext fun q=>?_⟩
  have a : M.unsplit (some (M.amplify c H)) (M.mixedBundle h A) (M.mixedBundle h B) q=
      c*M.unsplit (some H) (M.mixedBundle h A) (M.mixedBundle h B) q:=mul_assoc ..
  rw [a,u]
  simp only [c,mixedContact,curvatureValue,M.restore_mixed h w cal]
  ring

theorem serve_mixed (cal : M.E.α/2=M.E.γ) (l : ℤ)
    {s : M.Base (Aug X) n→Spatial} (hs : Measurable s)
    (D : Chord (M.Base (Aug X) n) d) (A B : Mixed n)
    (eq : d=degree (M.mixedBundle h A)+degree (M.mixedBundle h B)) (i j : Slot) :
    M.Route (Aug X) n true A.ids B.ids M.slab
      (fun q=>M.shift l (M.shared q.1) q.2.1*M.mixedContact w μ s D A B i j q) := by
  obtain ⟨H,b⟩:=M.mixed_vertex h w cal hs D A B eq i j
  rw [←b]
  exact M.retained_twist l H (M.mixedBundle h A) (M.mixedBundle h B)

end Model

end UV.OpticalMoment
