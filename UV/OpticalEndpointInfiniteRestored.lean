import UV.OpticalEndpointInfinitePhysical

/-! Exact restoration at the time chosen for a split, with the same clipped argument on the two Wilson halves and the ordered propagators. -/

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

variable {Y : Type} [MeasurableSpace Y]

theorem half_physical (F : Spatial→V) (L : V→L[ℝ] ℂ) (s : K.Base→Spatial)
    (u : K.Base→Directions d) (H : K.Half Y) {V₀ : K.Vertex} (a : H.hop=some V₀)
    (c : V₀.value=K.paidHop F L s u (K.degree H.ends))
    (e : Bool) (q : K.Point Y) (t : ℝ) :
    (K.scales e q.1.2.1 H.ends:ℂ)*H.value e q t=
      K.hop F L s u (q.1,K.M.clip t,q.2.2)*H.edge.value (q,K.M.clip t)*
      K.fields e H.ends q.1.1 q.1.2.1 (K.M.clip t) q.1.2.2 := by
  have z : (K.M.share (K.M.slice n) (q.1.1.val (K.M.clip t)):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (K.M.share_pos (q.1.1.property _ (K.M.clip_in t)) _).ne'
  rw [Half.value,a,localValue,c,mul_left_comm,K.field_strip,paidHop]
  dsimp only
  field_simp [z]

theorem adjoint_placement (e : Bool) (p : K.Path) (x : X) (t : ℝ) (z : Modes ℝ n)
    (A : List (Fin n)) :
    (K.scales e x A:ℂ)*K.tips e A p x t z=
      ((K.M.share (K.M.slice n) (p.val t):ℂ)^K.degree A)*
        (A.map fun i=>if e then conj (K.M.markedRead (K.openAt e i) (K.kind i) p t (K.k x i) (z i))
          else K.M.markedRead (K.openAt e i) (K.kind i) p t (K.k x i) (z i)).prod :=
  K.field_strip e A p x t z

end Fiber

end ContinuousLoop

end UV.OpticalMoment
