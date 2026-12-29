import UV.CriticalWilsonInterchange
import UV.CriticalWilsonGraphAbsolute
import UV.CriticalWilsonDividedLimit

/-! Real-charge and matched critical theorems for the complete source. The joint differentiability assertions include the original shift and mixed differentiation on either side of the charge derivatives. -/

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
local notation "μ" => commonGaussian 4
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (G:Ground) (F:Family I)
local notation "Z" => (DepthPoint × Sample)
variable (a:B.Admitted G)

open UV.HeatLinkMarks.ElectricOrders
local notation "ν" => (volume:Measure DepthPoint)

def ProbeLaw (d:WithTop ℕ∞) (F:Family I):Prop:=
  ∀ (L:List E) (x:E),
    ContDiff ℝ d (B.varied v w G F L x) ∧ ContDiff ℝ d (B.relative v w G F L x) ∧
    ∀ n:ℕ,(n:WithTop ℕ∞)≤d →
      MixedOrder L (B.integrated v w G F) (B.varied v w G F L) n ∧
      MixedOrder L (B.ratio v w G F) (B.relative v w G F L) n ∧
      (∀ e,Integrable (B.under v w G F n x e) totalLaw ∧
        iteratedDeriv n (B.integrated v w G F x) e=∫ z:Z,B.under v w G F n x e z ∂totalLaw) ∧
      (∀ e,B.Absolute v w G (varyMany L F.change x) n e ∧
        iteratedDeriv n (B.varied v w G F L x) e=B.native v w G (varyMany L F.change x) n e)

theorem probes (d:WithTop ℕ∞) (h:d=2 ∧ B.Admitted G ∨ d=(∞:WithTop ℕ∞) ∧ B.SmoothRange G):
    B.ProbeLaw v w G d F:=by
  intro L x
  have r:B.Admitted G:=h.elim And.right (fun k=>k.2.admits)
  have m:=(F.lawful.many L).insert x
  have k:=B.variation_change v w G F r L x
  refine ⟨?_,?_,fun n hn=>?_⟩
  · rw [k.1]
    rcases h with ⟨rfl,q⟩|⟨rfl,q⟩
    · exact (B.twice v w G m q).1
    exact (B.all_orders v w G m q).1
  · rw [k.2]
    rcases h with ⟨rfl,q⟩|⟨rfl,q⟩
    · exact B.normalized_twice v w G m q
    exact B.normalized_smooth v w G m q
  have p:B.RangeOrder G n:=by
    rcases h with ⟨rfl,q⟩|⟨_,q⟩
    · exact Or.inl ⟨q,by exact_mod_cast hn⟩
    exact Or.inr q
  refine ⟨B.mixed_raw v w G F p L,B.mixed_quotient v w G F p L,
    B.exchange_shift v w G F r p x,fun e=>?_⟩
  rw [k.1]
  exact ⟨B.actual v w G m (B.range_local v w G p) e,B.charge_native v w G p m e⟩

theorem matched_critical_charge (h:B.Matched G) (P:Modes.Input B.D I):
    B.ProbeLaw v w G 2 P.family ∧
    (6/7<B.α → B.ProbeLaw v w G ∞ P.family):=
  ⟨B.probes v w G P.family 2 (Or.inl ⟨rfl,h.admits⟩),
   fun k=>B.probes v w G P.family ∞ (Or.inr ⟨rfl,Or.inr ⟨h.admits,k⟩⟩)⟩

include a
theorem real_charge (P:Modes.Input B.D I):
    Continuous (B.vacuum G) ∧
    (∀ e,Integrable (B.jointMass G e) totalLaw ∧
      B.vacuum G e = ((∫ z,B.jointMass G e z ∂totalLaw:ℝ):ℂ) ∧
      1≤∫ z,B.jointMass G e z ∂totalLaw) ∧
    B.ProbeLaw v w G 2 P.family ∧
    (B.SmoothRange G → B.ProbeLaw v w G ∞ P.family) ∧
    (∀ p:Pattern B.D.reciprocal,
      (∀ t:DepthPoint,Summable (fun y=>‖p.term B.m (B.σ t) t.val y‖)) ∧
      Integrable (fun t:DepthPoint=>B.tilted G t*∑' y,‖p.term B.m (B.σ t) t.val y‖) ν):=
  ⟨(B.twice (l:=0) Fin.elim0 Fin.elim0 G (constant_insert 1) a).1.continuous,
   B.partition G a,B.probes v w G P.family 2 (Or.inl ⟨rfl,a⟩),
   fun s=>B.probes v w G P.family ∞ (Or.inr ⟨rfl,s⟩),B.absolute_patterns G a⟩

end Chords
end UV.CriticalWilson
