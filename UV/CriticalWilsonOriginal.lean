import UV.CriticalWilsonDividedLimit
import UV.CriticalWilsonResummed

/-! Bare coefficients of the original charged action at arbitrary smooth shifts and external sources. First take the fixed-leg graph limit. Only then sum the probe degrees, independently at each electric order. -/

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

def ExternalSeries (J:Sample→ℂ) (R S:ℕ→ℂ):Prop:=
  ∃ (P:Finset ℕ→Sample→ℂ) (U W:Finset ℕ→ℕ→ℂ),
    (∀ X,Tendsto (fun N=>P N X) atTop (𝓝 (J X))) ∧
    (∀ N,B.GraphLimit v w G (P N) (U N) (W N)) ∧
    (∀ n,Tendsto (fun N=>U N n) atTop (𝓝 (R n))) ∧
    ∀ n,Tendsto (fun N=>W N n) atTop (𝓝 (S n))

include a
theorem source_series {J:Sample→ℂ} (h:Resummed B.D J):
    B.ExternalSeries v w G J (B.jet v w G J) (B.quotientJet v w G J):=by
  obtain ⟨_,P,U,f,u,p,k⟩:=h
  have m:=B.approximate v w G a P U (fun N=>(f N).insert) u p k
  exact ⟨P,fun N=>B.jet v w G (P N),fun N=>B.quotientJet v w G (P N),k,
    fun N=>B.graph_limit v w G a (f N),m,
    limit_division (A:=fun N=>B.jet v w G (P N)) (B.vjet G) m⟩

theorem fixed_coefficients {J:Sample→ℂ} (f:Fourier B.D J) (n:ℕ) (p:B.RegularOrder G n):
    response (B.value v w G J) n=B.bare v w f G n ∧
    response (B.normalized v w G J) n=divideSeries (B.bare v w f G) (B.freeSeries G) n:=by
  rw [B.ordinary v w G f.insert a n p,B.ordinary_normalized v w G f.insert a n p,
    B.bare_series v w f G a,B.divided_series v w f G a]
  exact ⟨rfl,rfl⟩

end Chords
end UV.CriticalWilson
