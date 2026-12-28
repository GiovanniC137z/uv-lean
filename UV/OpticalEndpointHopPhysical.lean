import UV.OpticalEndpointHopOperator
import UV.OpticalEndpointHopNeumann
import UV.OpticalEndpointHopExpanded

/-! One marked heat hop belongs to exactly one shore. Arbitrary left and right lists at that hop stay there, including a photon contracted on the same hop. The second shore carries any other end phases. -/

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
variable (M : Model false)
open Hopping
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
    {n:ℕ} {ν:Measure Y} [SFinite ν] {l r:List (Fin n)}

abbrev EndLink (X Y:Type) [MeasurableSpace X] [MeasurableSpace Y] (n:ℕ) :=
  M.Mask (fun q:M.Point X Y n × ℝ=>q.1.1.1)

variable (H:M.Vertex X n) (A B C D:Bundle n)
    (u:∀ i∈B.ids,boundaryTip (B.tip i)) (v:∀ i∈C.ids,boundaryTip (C.tip i))
    (a b:M.EndLink X Y n)

def cutHop : M.Shore X Y n :=
  ⟨⟨some H,A,a⟩,B,u⟩
def cutOther : M.Shore X Y n :=
  ⟨⟨none,D,b⟩,C,v⟩

theorem actual_sides (q:M.Point X Y n) {t:ℝ} (h:t∈Icc 0 M.T) :
    (M.cutHop H A B u a).value false q t=
      M.unsplit (some H) A B (q.1,t,q.2.2)*a.value (q,t) ∧
    (M.cutOther C D v b).value true q t=
      M.unsplit none C D (q.1,t,q.2.2)*b.value (q,t) := by
  simp only [cutHop,cutOther,Shore.value,Half.value,unsplit,M.clip_self h,
    Bool.not_true,Bool.not_false]
  constructor <;> ring

theorem original_loop {W:M.Point X Y n→ℂ} (h:M.Route X n true l r ν W) :
    M.Bare X n (l++(A.ids++C.ids)) (r++(D.ids++B.ids))
      (ν.prod (Measure.count.prod volume))
      (M.mixedLoop W (M.cutHop H A B u a) (M.cutOther C D v b)) :=
  Bare.original h (M.cutHop H A B u a) (M.cutOther C D v b)

theorem original_matrix (W:M.Point X Y n→ℂ) (q:M.Point X Y n) (hi:M.inside q.1.1) :
    let F:=M.cutHop H A B u a
    let G:=M.cutOther C D v b
    let K:=Hopping.kernel M.T (W q) (F.value false q) (G.value true q)
    (∀ ξ,M.mixedLoop W F G (q.1,q.2.1,q.2.2,ξ)=planeMatrix K ξ ξ) ∧
    Integrable (fun ξ=>planeMatrix K ξ ξ) ∧
    (∫ ξ,planeMatrix K ξ ξ)=∫ y,K y y := by
  intro F G K
  obtain ⟨p,w⟩:=carrier_trace M.ht (W q) (F.bounded false q hi) (G.bounded true q hi)
  exact ⟨fun ξ=>(p ξ).symm,w⟩

theorem scalar_inverse (hb:M.E.b=0) (small:2*|M.g|<M.m) (p:M.Path) (k:Site)
    (i j:Bool) {s t:ℝ} (hs:s∈Icc 0 M.T) (ht:t∈Icc 0 M.T)
    (h:t≠s ∨ i≠j ∨ i=true) :
    HasSum (fun n=>M.unscaled.jet
      (M.unscaled.field p (fun _=>1) k) j s n i t)
      (M.unscaled.G p (fun _=>1) k i j t s) :=
  M.unscaled.neumann_exact (M.unscaled.drive_c _ _ continuous_const)
    (M.unscaled.scalar_price hb _ _ (fun _=>norm_one)) small j hs i ht h

theorem scalar_symbol (hb:M.E.b=0) (p:M.Path) (k:Site) {t:ℝ} (h:t∈Icc 0 M.T) :
    M.unscaled.field p (fun _=>1) k t=
      (M.g*exp (-(M.κ*p.val t)*‖M.momentum k‖^2):ℝ) := by
  rw [field,drive,mul_one,(M.unscaled_data p h k).2.2.2,hb,pow_zero,mul_one]

end Model

end UV.OpticalMoment
