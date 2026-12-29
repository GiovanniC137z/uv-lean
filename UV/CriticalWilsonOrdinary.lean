import UV.CriticalWilsonResponse

/-! Normalized and unnormalized ordinary derivatives at the origin. Triangular division uses the same integrated coefficients as the asymptotic expansion. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (G:Ground)
local notation "μ" => commonGaussian 4
local notation "ν" => (volume:Measure DepthPoint)
variable {J:Sample→ℂ} (h:Insert J)
open scoped Asymptotics
variable (a:B.Admitted G)

def RegularOrder (n:ℕ):Prop :=
  n≤2 ∨ B.SmoothRange G ∨ (n=3 ∧ 6/11<B.α)

theorem RegularOrder.lower {B:Chords} {G:Ground} {n:ℕ} (l:B.RegularOrder G n) (i:ℕ) (b:i≤n):
    B.RegularOrder G i:=by
  rcases l with p|p|⟨rfl,d⟩
  · exact Or.inl (b.trans p)
  · exact Or.inr (Or.inl p)
  rcases b.eq_or_lt with j|j
  · exact Or.inr (Or.inr ⟨j,d⟩)
  exact Or.inl (by omega)

include h a
theorem ordinary (n:ℕ) (k:B.RegularOrder G n):
    response (B.value v w G J) n=B.jet v w G J n:=by
  apply response_match
  have p:B.Exchange v w G J n ∨ (n=3 ∧ 6/11<B.α):=by
    rcases k with l|l|l
    · exact Or.inl ((B.twice v w G h a).2 _ l)
    · exact Or.inl ((B.all_orders v w G h l).2 _)
    · exact Or.inr l
  rcases p with m|⟨rfl,l⟩
  · rw [m.1];exact (m.2.2 0).2.2
  rw [show 3=2+1 by rfl,iteratedDeriv_succ]
  exact (B.third v w G h a l).deriv

theorem third_at (c:6/11<B.α):ThirdAt (B.value v w G J):=by
  have m:=B.third v w G h a c
  simpa only [ThirdAt,iteratedDeriv_succ,iteratedDeriv_zero] using m.differentiableAt

theorem quotient_three (c:6/11<B.α):ThirdAt (B.normalized v w G J):=
  quotient_third (f:=B.value v w G J) (B.normalized_twice v w G h a)
    (B.twice (l:=0) Fin.elim0 Fin.elim0 G (constant_insert 1) a).1
    (fun x=>(div_mul_cancel₀ _ (B.nonzero G a x)).symm) (B.nonzero G a)
    (B.third_at v w G h a c) (B.third_at (l:=0) Fin.elim0 Fin.elim0 G (constant_insert 1) a c)

theorem ordinary_normalized (n:ℕ) (k:B.RegularOrder G n):
    response (B.normalized v w G J) n=B.quotientJet v w G J n:=by
  have d:=B.nonzero G a
  have r (x:ℝ):B.value v w G J x=B.normalized v w G J x*B.vacuum G x:=(div_mul_cancel₀ _ (d x)).symm
  apply divide_match (B:=(B.vjet G)) (A:=B.jet v w G J)
    (by rw [B.zero_vjet G a];exact d 0)
  intro i l
  rw [←B.ordinary v w G h a i (k.lower _ l)]
  have t: response (B.value v w G J) i=
      ∑ j∈Finset.range (i+1),response (B.normalized v w G J) j*response (B.vacuum G) (i-j):=by
    by_cases u:B.SmoothRange G
    · rw [funext r]
      exact charge_product (B.normalized_smooth v w G h u) (B.all_orders (l:=0)
        Fin.elim0 Fin.elim0 G (constant_insert 1) u).1 i
    have b:=k.lower i l
    have p:i≤2 ∨ i=3 ∧ 6/11<B.α:=by exact b.imp_right fun q=>q.resolve_left u
    refine small_response (B.normalized_twice v w G h a) (B.twice (l:=0)
      Fin.elim0 Fin.elim0 G (constant_insert 1) a).1 r (by rcases p with l|l <;> omega) ?_
    intro eq
    have c:=(p.resolve_left (by omega)).2
    exact ⟨B.quotient_three v w G h a c,B.third_at (l:=0) Fin.elim0 Fin.elim0 G (constant_insert 1) a c⟩
  rw [t]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (_ * ·) (B.ordinary (l:=0) Fin.elim0 Fin.elim0 G (constant_insert 1) a _
    (k.lower (i-j) ((Nat.sub_le ..).trans l)))

end Chords
end UV.CriticalWilson
