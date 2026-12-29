import UV.CriticalWilsonSmeared

/-! External-mode convergence for the singly normalized bare coefficients at every finite order. The same approximants and the same vacuum are used at every order. -/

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

theorem limit_division {ι:Type} {f:Filter ι} {A:ι→ℕ→ℂ} {C:ℕ→ℂ} (W:ℕ→ℂ)
    (h:∀ n,Tendsto (fun i=>A i n) f (𝓝 (C n))) (n:ℕ):
    Tendsto (fun i=>divideSeries (A i) W n) f (𝓝 (divideSeries C W n)):=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    simp only [fun i=>divideSeries.eq_1 (A i) W n,divideSeries.eq_1 C W n]
    exact ((h n).sub (tendsto_finset_sum _ (fun j _=>(ih j.val j.isLt).mul_const _))).div_const _

def freeSeries:=B.bare (l:=0) Fin.elim0 Fin.elim0 (fixed_one B.D 1) G

def GraphLimit (J:Sample→ℂ) (R S:ℕ→ℂ):Prop:=
  ∃ (P:Finset MeanZeroMode→Sample→ℂ) (f:∀ W,Fourier B.D (P W)),
    (∀ X,Tendsto (fun W=>P W X) atTop (𝓝 (J X))) ∧
    (∀ n,Tendsto (fun W=>B.bare v w (f W) G n) atTop (𝓝 (R n))) ∧
    ∀ n,Tendsto (fun W=>divideSeries (B.bare v w (f W) G) (B.freeSeries G) n) atTop (𝓝 (S n))

include a
theorem graph_limit {J:Sample→ℂ} (h:Lifted B.D J):
    B.GraphLimit v w G J (B.jet v w G J) (B.quotientJet v w G J):=by
  obtain ⟨P,f,t,b⟩:=B.smear_series v w G a h
  refine ⟨P,f,t,b,?_⟩
  rw [quotientJet,vjet,B.bare_series (l:=0) Fin.elim0 Fin.elim0 (fixed_one B.D 1) G a]
  exact limit_division (A:=fun W=>B.bare v w (f W) G) (B.freeSeries G) b

end Chords
end UV.CriticalWilson
