import UV.HeatBulkMarkedPair

/-! The background second difference of the two-test radial integrand uses the same three directed terms for all radii. Its expected bound has exactly two powers of charge in addition to the test costs. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open Matrix FiniteHop
variable {I:Type}
variable [Fintype I] {P K L U:Table I}
variable [DecidableEq I]


variable {Q:Table I} {A B C:ArrayField Ω I}
def radialGap (A B C:ArrayField Ω I):ArrayField Ω I:=
  fun x t s=>gap (A x t s) (B x t s) (C x t s) t.val

structure Packet (μ:Measure Ω) (c:ℝ) (P K Q:Table I) (A B C:ArrayField Ω I):Prop where
  h:Stable μ c K A
  k:Stable μ c K B
  l:Stable μ c K C
  a:Good P A
  b:Good P B
  d:Good P C
  pos:NN P
  test:∃ L:Table I, Stable μ c L (B-A) ∧ Stable μ c L (C-A) ∧ ∀ i j,L i j^2≤K i j*Q i j
  contact:Stable μ c Q ((B-A)+(C-A))

theorem Packet.radial (a:Packet μ c P K Q A B C) (hc:0≤c):
    Stable μ c ((256:ℝ) • limitTable (reserveTable P K) K Q) (radialGap A B C):=by
  obtain ⟨L,g,h,s⟩:=a.test
  have i:=a.h.inverse a.a a.pos hc
  have j:=a.k.inverse a.b a.pos hc
  have k:=a.l.inverse a.d a.pos hc
  have r:=i.triple (middle_bound g h a.contact j k a.h.nn s) i
  rw [folded] at r
  have e:radialGap A B C=invert A*middle A B C (invert B) (invert C)*invert A:=by
    funext x t z
    exact gap_expand (a.a x t z).1 (a.b x t z).1 (a.d x t z).1 _
  rw [e];exact r

theorem Pulse.delta {f:Path Ω} {p:ℝ} (a:Pulse μ c p f) (hc:0≤c):
    ∃ w:Ω→ℝ, Integrable w μ ∧ (∫ x,w x ∂μ)≤c*p ∧
      ∀ᵐ x ∂μ,∀ t,‖(f x t up-f x t none)+(f x t down-f x t none)‖≤w x:=by
  obtain ⟨_,r,_,_,i,d,v⟩:=a
  exact ⟨_,i.const_mul c,by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left d hc,
    v.mono fun _ t s=>(t s).second⟩

end Fluctuation
end UV.HeatBulk
