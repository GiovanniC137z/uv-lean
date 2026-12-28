import UV.OpticalEndpointInfiniteHop

/-! Per-visit reconstruction after stripping the spatial scales. Additional derivatives can be placed at any hop on the closed path. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open Product Model

namespace Fiber
variable {X : Type} [MeasurableSpace X] {n : ℕ} (K : Fiber X n)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
open UV.FixedShell

def degree (A : List (Fin n)) := (A.map fun i=>orders (K.kind i)).sum

def fields (e : Bool) (A : List (Fin n)) (p : K.Path) (x : X) (t : ℝ) (z : Modes ℝ n) :=
  (A.map fun i=>K.M.signedRead (K.openAt e i) (K.kind i) e p t (K.k x i) (z i)).prod

theorem field_strip (e : Bool) (A : List (Fin n)) (p : K.Path) (x : X) (t : ℝ) (z : Modes ℝ n) :
    (K.scales e x A:ℂ)*K.tips e A p x t z =
    (K.M.share (K.M.slice n) (p.val t):ℂ)^(K.degree A)*K.fields e A p x t z := by
  unfold scales tips degree fields
  induction A with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,Complex.ofReal_mul,pow_add]
    rw [mul_mul_mul_comm,ih]
    unfold factor face
    rw [K.M.signed_strip]
    ring

theorem full_hop (F : Spatial→V) (L : V→L[ℝ] ℂ) (s : K.Base→Spatial) (u : K.Base→Directions d)
    (A B : List (Fin n)) {H : K.Vertex} (c : H.value=K.paidHop F L s u (K.degree A+K.degree B))
    (q : K.Base) {t : ℝ} (ht : t∈Icc (0:ℝ) K.M.T) (k : Spatial) :
    ((K.scales false q.2.1 A*K.scales true q.2.1 B:ℝ):ℂ)*K.unsplit (some H) A B (q,t,k)=
    K.hop F L s u (q,t,k)*(K.fields false A q.1 q.2.1 t q.2.2*K.fields true B q.1 q.2.1 t q.2.2) := by
  let y : ℂ:=K.M.share (K.M.slice n) (q.1.val t)
  have z : y≠0:=Complex.ofReal_ne_zero.mpr (K.M.share_pos (q.1.property t ht) _).ne'
  change _*(H.value _*(_*_))=_
  rw [c,Complex.ofReal_mul,mul_left_comm, mul_mul_mul_comm (K.scales false q.2.1 A:ℂ),
    K.field_strip,K.field_strip]
  unfold paidHop
  dsimp only
  rw [pow_add]
  dsimp [y] at z
  field_simp [z]

end Fiber

end ContinuousLoop

end UV.OpticalMoment
