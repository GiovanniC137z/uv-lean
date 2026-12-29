import UV.CriticalWilsonTested

/-! Ordered lists of arbitrary real Fréchet directions model every finite mixed variation. Directions may repeat and a single direction can vary both the shift and the external probe. -/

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
variable {A:(Sample→ℝ)→Prop} {J K:(I→ℝ)→Sample→ℂ}
open Chords Variation
local notation "Z" => (DepthPoint × Sample)

def mixed : List E→(E→ℂ)→E→ℂ
  | [],f=>f
  | u::l,f=>mixed l (fun x=>fderiv ℝ f x u)

def varyMany : List E→(E→Sample→ℂ)→E→Sample→ℂ
  | [],J=>J
  | u::l,J=>varyMany l (vary J u)

theorem Variation.many (h:Variation A J) (l:List E):Variation A (varyMany l J):=by
  induction l generalizing J with
  | nil=>exact h
  | cons u l ih=>exact ih (h.derivative u)

theorem mixed_eval {T:(DepthPoint × Sample)→ℂ} (g:Tested T) (h:Variation A J) (l:List E):
    mixed l (evaluate T J)=evaluate T (varyMany l J):=by
  induction l generalizing J with
  | nil=>rfl
  | cons u l ih=>
    rw [mixed,varyMany]
    simp_rw [g.evaluate_vary h]
    exact ih (h.derivative u)

omit [Fintype I] in
theorem vary_many (l:List E) (x:E) (X:Sample):varyMany l J x X=mixed l (fun y=>J y X) x:=by
  induction l generalizing J with
  | nil=>rfl
  | cons u l ih=>rw [varyMany,mixed,ih];rfl

theorem mixed_const (l:List E) (f:E→ℂ) (s:ContDiff ℝ ∞ f) (c:ℂ):
    mixed l (fun x=>f x*c)=fun x=>mixed l f x*c:=by
  induction l generalizing f with
  | nil=>rfl
  | cons u l ih=>
    rw [mixed,mixed]
    have e (x:E):fderiv ℝ (fun y=>f y*c) x u=fderiv ℝ f x u*c:=by
      rw [((s.differentiable (by simp) x).hasFDerivAt.mul_const c).fderiv,mul_comm]
      rfl
    simp_rw [e]
    exact ih _ (Variation.scalar_jet s u)


end UV.CriticalWilson
