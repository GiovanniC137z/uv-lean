import UV.CriticalWilsonLocal

/-! Ordinary C² under the endpoint hypothesis for every α>0. All charge orders are covered in the strict regime and at matching coefficients above 6/7. -/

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

def SmoothRange:=B.Strict G ∨ B.Admitted G ∧ 6/7<B.α

theorem SmoothRange.admits {B:Chords} {G:Ground} (a:B.SmoothRange G):B.Admitted G:=by
  rcases a with (a|⟨a,c⟩)|a
  · exact Or.inl a
  · exact Or.inr ⟨a,c.le⟩
  exact a.1

theorem Matched.admits {B:Chords} {G:Ground} (a:B.Matched G):B.Admitted G:=Or.inr ⟨a.1,a.2.le⟩

theorem bound_two (a:B.Admitted G) (n:ℕ) (c:n≤2):B.LocalBound v w G n:=
  B.local_of_global v w G (show -1<B.α/2-1 by linarith [B.hα])
    (B.critical_two v w G a (by linarith [B.hα]) n c)

theorem bound_all (a:B.SmoothRange G) (n:ℕ):B.LocalBound v w G n:=by
  rcases a with a|⟨a,l⟩
  · exact B.local_of_global v w G (show (-1:ℝ)<0 by norm_num) (B.strict_orders v w G a n _)
  exact fun K k=>⟨0,by norm_num,B.window_orders v w G a k le_rfl (by linarith) n 0⟩

def Exchange (J:Sample→ℂ) (n:ℕ):Prop:=
  iteratedDeriv n (B.value v w G J) = B.derivative v w G J n ∧
  Continuous (iteratedDeriv n (B.value v w G J)) ∧ ∀ e:ℝ,B.Absolute v w G J n e

include h
theorem exchanges (n:ℕ) (a:∀ i≤n,B.LocalBound v w G i): B.Exchange v w G J n:=by
  have eq:iteratedDeriv n (B.value v w G J)=B.derivative v w G J n:=by
    induction n with
    | zero=>rw [iteratedDeriv_zero,B.derivative_zero]
    | succ n ih=>
      rw [iteratedDeriv_succ,ih (fun i j=>a i (by omega))]
      exact funext fun e=>(B.next_order v w G h (a n (by omega)) (a (n+1) le_rfl) e).deriv
  refine ⟨eq,?_,B.actual v w G h (a n le_rfl)⟩
  rw [eq]
  exact B.continuous_order v w G h (a n le_rfl)

theorem twice (a:B.Admitted G):
    ContDiff ℝ 2 (B.value v w G J) ∧ ∀ n≤2,B.Exchange v w G J n:=by
  have b:=B.bound_two v w G a
  have d (n:ℕ) (l:n≤2):=B.exchanges v w G h n (fun i m=>b i (m.trans l))
  refine ⟨?_,d⟩
  change ContDiff ℝ (↑(2:ℕ)) _
  refine contDiff_nat_iff_iteratedDeriv.mpr ⟨fun n l=>(d n l).2.1,?_⟩
  intro n l
  rw [(d n l.le).1]
  exact fun e=>(B.next_order v w G h (b n l.le) (b _ l) e).differentiableAt

theorem all_orders (a:B.SmoothRange G):
    ContDiff ℝ ∞ (B.value v w G J) ∧ ∀ n,B.Exchange v w G J n:=by
  have b:=B.bound_all v w G a
  have d (n:ℕ):=B.exchanges v w G h n (fun i _=>b i)
  refine ⟨?_,d⟩
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [(d n).1]
  exact fun e=>(B.next_order v w G h (b n) (b (n+1)) e).differentiableAt

end Chords
end UV.CriticalWilson
