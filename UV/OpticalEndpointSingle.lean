import UV.OpticalEndpointSecond

/-! One-contact reduction in the same measure as the full graph. The two halves are Fourier transformed separately. All the differentiated photon factors remain on their respective time ends. -/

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
variable {cal : Bool} (M : Model cal)

variable {X : Type} [MeasurableSpace X] {n : ℕ}

def front (H : M.Vertex X n) (A : Bundle n) : M.Half X ℝ n :=
  ⟨some H,A,Mask.one M _⟩

abbrev Live (X : Type) (n : ℕ) := M.Point X ℝ n × ℝ
abbrev Edge (X : Type) [MeasurableSpace X] (n : ℕ) := M.Mask (fun q : M.Live X n=>q.1.1.1)

def reverseFlow (φ : M.Phase X) (i : Bool) (q : M.Live X n) :=
  M.bridge q.1.1.1 (φ.value (q.1.1.1,q.1.1.2.1)) q.1.2.2 i (M.clip q.2) q.1.2.1

theorem reverse_price (φ : M.Phase X) (i : Bool) (n : ℕ) :
    ∃ H : M.Edge X n,H.value=M.reverseFlow φ i := by
  let f (q : M.Live X n) := (q.1.1.1,q.1.1.2.1)
  have m : Measurable f := measurable_fst.fst.fst.prodMk measurable_fst.fst.snd.fst
  have e : Measurable (Function.uncurry (fun q=>φ.value (f q))) :=
    φ.m.comp ((m.comp measurable_fst).prodMk measurable_snd)
  exact M.bridge_mask (p:=fun q : M.Live X n=>q.1.1.1) (k:=fun q=>q.1.2.2)
    (s:=Prod.snd) (t:=fun q=>q.1.2.1) (φ:=fun q=>φ.value (f q))
    measurable_fst.fst.fst measurable_fst.snd.snd measurable_snd measurable_fst.snd.fst e
    (fun q=>φ.c (f q)) (fun q=>φ.unit (f q)) i

def back (E : M.Edge X n) (B : Bundle n) : M.Half X ℝ n :=
  ⟨none,B,E⟩

def singleTrace (H : M.Vertex X n) (E : M.Edge X n) (A B : Bundle n) :=
  M.loop M.extra (M.front H A) (M.back E B)

theorem single_graph (H : M.Vertex X n) (E : M.Edge X n) (A B : Bundle n) :
    M.Graph X n A.ids B.ids (M.slab.prod (Measure.count.prod volume))
      (M.singleTrace H E A B) :=
  Graph.trace M.extra_route (M.front H A) (M.back E B)

def contact (H : M.Vertex X n) (A B : Bundle n) (q : M.Base X n) (k : Site) (s : ℝ) :=
  M.unsplit (some H) A B (q,M.clip s,k)

theorem freeze (H : M.Vertex X n) (A B : Bundle n) (q : M.Base X n) (k : Site)
    (h : M.inside q.1) : proper (M.contact H A B q k) := by
  let P:= (q,(0:ℝ),k)
  let F:=M.front H A
  let G:=M.back (X:=X) (Mask.one M _) B
  obtain ⟨m,c,a⟩:=F.bounded false P h
  obtain ⟨d,u,b⟩:=G.bounded true P h
  have e : M.contact H A B q k=fun s=>F.value false P s*G.value true P s := by
    funext s
    simp [contact,unsplit,F,G,front,back,Half.value,P,localValue,Mask.one,Mask.fixed,mul_assoc]
  rw [e]
  refine ⟨m.mul d,c*u,fun s=>?_⟩
  rw [norm_mul]
  exact mul_le_mul (a _) (b _) (norm_nonneg _) ((norm_nonneg _).trans (a s))

theorem contact_port (H : M.Vertex X n) (E : M.Edge X n) (A B : Bundle n)
    (q : M.Base X n) (k : Site) (h : M.inside q.1) (t : ℝ) :
    (∫ ξ,M.singleTrace H E A B (q,t,k,ξ))=
      ∫ s,M.extra (q,t,k)*(M.contact H A B q k s*E.value ((q,t,k),M.clip s)) ∂M.slab := by
  unfold singleTrace
  rw [(M.loop_sewn M.extra (M.front H A) (M.back E B) (q,t,k) h).2,integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun s=>by
    simp [contact,unsplit,front,back,Half.value,localValue,Mask.one,Mask.fixed]
    ring

end Model

end UV.OpticalMoment
