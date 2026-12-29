import UV.CriticalWilsonOriginal
import UV.CriticalWilsonResults

/-! At the matched endpoint distinguish the Peano expansions, the ordinary third derivative at zero, and ordinary derivatives on an interval. Every polynomial coefficient is a Wick limit of the original action. The finite-Fourier formula needs no external limiting process. -/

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

variable (P:Modes.Input B.D I) (L:List (I→ℝ))
include a in
theorem fixed_mixed (f:P.Finite) (n:ℕ) (p:B.RegularOrder G n):
    response (B.varied v w G P.family L 0) n=
      B.bare v w (P.family.fixed_variations (P.fixed f) L) G n ∧
    response (B.relative v w G P.family L 0) n=divideSeries
      (B.bare v w (P.family.fixed_variations (P.fixed f) L) G) (B.freeSeries G) n:=by
  have d:=B.variation_change v w G P.family a L 0
  rw [d.1,d.2]
  exact B.fixed_coefficients v w G a (P.family.fixed_variations (P.fixed f) L) n p

def OriginLaw (J:Sample→ℂ) (C R:ℕ→ℂ) (f g:ℝ→ℂ):Prop:=
  (∀ n,B.Absolute v w G J n 0 ∧
    C n=(n.factorial:ℝ)⁻¹ • ∫ t:DepthPoint,iteratedDeriv n (B.radial v w G J t) 0) ∧
  R=divideSeries C (B.freeSeries G) ∧
  (∀ N,B.Allows G N→ExpansionAt f C N ∧ ExpansionAt g R N) ∧
  (∀ n,B.RegularOrder G n→ response f n=C n ∧ response g n=R n) ∧
  (6/11<B.α→HasDerivAt (iteratedDeriv 2 f) (B.native v w G J 3 0) 0 ∧ ThirdAt g) ∧
  (∀ ρ:ℝ,0<ρ→0<7*B.α-6+4*ρ→∀ N,Quantified f C N ((G.d+1)/ρ))

include a in
theorem charge_jet {J:Sample→ℂ} (h:Insert J):
    B.OriginLaw v w G J (B.jet v w G J) (B.quotientJet v w G J)
      (B.value v w G J) (B.normalized v w G J):=by
  refine ⟨fun n=>⟨B.origin_absolute v w G h a n,?_⟩,?_,fun N p=>
    ⟨B.expansion v w G h a N p,B.normalized_expansion v w G h a N p⟩,
    fun n p=>⟨B.ordinary v w G h a n p,B.ordinary_normalized v w G h a n p⟩,fun c=>
    ⟨B.third v w G h a c,B.quotient_three v w G h a c⟩,
    fun _ b k=>B.origin_quantitative v w G h a b k⟩
  · rw [jet,←(B.origin_absolute v w G h a n).2.2];rfl
  rw [quotientJet,vjet,B.bare_series (l:=0) Fin.elim0 Fin.elim0 (fixed_one B.D 1) G a];rfl

theorem weak_charge_origin (m:B.Matched G) (x:E):
    ∃ C R:ℕ→ℂ,B.OriginLaw v w G (varyMany L P.family.change x) C R
      (B.varied v w G P.family L x) (B.relative v w G P.family L x) ∧
      B.ExternalSeries v w G (varyMany L P.family.change x) C R ∧
      (x=0→B.GraphLimit v w G (varyMany L P.family.change x) C R):=by
  have d:=B.variation_change v w G P.family m.admits L x
  rw [d.1,d.2]
  refine ⟨_,_,B.charge_jet v w G m.admits ((P.family.lawful.many L).insert x),
    B.source_series v w G m.admits (P.resummed L x),?_⟩
  rintro rfl
  exact B.graph_limit v w G m.admits (P.lifted L)

end Chords
end UV.CriticalWilson
