import UV.CriticalWilsonChordLaw

/-! Moment budgets for a depth-dependent measurable envelope. Uniformity of all integer moments is retained when taking maxima or multiplying by deterministic constants. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)
open UV.RelativeSoft.FlatPhoton
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical

structure Budget (T:ℕ→ℝ) (Y:Sample→ℝ):Prop where
  nn:∀ X,0≤Y X
  meas:Measurable Y
  integ:∀ n:ℕ, Integrable (fun X=>(Y X)^n) (commonGaussian 4)
  bound:∀ n:ℕ, (∫ X,(Y X)^n ∂commonGaussian 4)≤T n

def initial (n:ℕ) := ∫ X,(chordSize X)^n ∂commonGaussian 4

theorem initial_budget : Budget initial chordSize :=
  ⟨fun X=>zero_le_one.trans (chordSize_one X),chordSize_meas,chord_moments,fun _=>le_rfl⟩

variable {T S:ℕ→ℝ} {Y Z:Sample→ℝ}

theorem budget_dominate (h:∀ X,0≤Y X) (m:Measurable Y)
    (d:∀ n:ℕ, ∃ f:Sample→ℝ, Integrable f (commonGaussian 4) ∧
      (∫ X,f X ∂commonGaussian 4) ≤ T n ∧ ∀ X, (Y X)^n≤f X): Budget T Y:=by
  have i (n:ℕ):Integrable (fun X=>(Y X)^n) (commonGaussian 4):=by
    obtain ⟨f,hf,_,b⟩:=d n
    exact hf.mono' (m.pow_const n).aestronglyMeasurable
      (.of_forall fun X=>(Real.norm_of_nonneg (pow_nonneg (h X) n)).trans_le (b X))
  refine ⟨h,m,i,fun n=>?_⟩
  obtain ⟨f,hf,e,b⟩:=d n
  exact (integral_mono (i n) hf b).trans e

theorem Budget.max (a:Budget T Y) (b:Budget S Z):Budget (fun n=>T n+S n) (fun X=>max (Y X) (Z X)):=by
  apply budget_dominate (fun X=>(a.nn X).trans (le_max_left ..)) (a.meas.max b.meas)
  intro n
  refine ⟨fun X=>Y X^n+Z X^n,(a.integ n).add (b.integ n),?_,fun X=>?_⟩
  · rw [integral_add (a.integ n) (b.integ n)]
    exact add_le_add (a.bound n) (b.bound n)
  rcases le_total (Y X) (Z X) with l|l
  · rw [max_eq_right l]
    exact le_add_of_nonneg_left (pow_nonneg (a.nn X) n)
  · rw [max_eq_left l]
    exact le_add_of_nonneg_right (pow_nonneg (b.nn X) n)

theorem Budget.scale (a:Budget T Y) {c:ℝ} (hc:0≤c):Budget (fun n=>c^n*T n) (fun X=>c*Y X):=by
  refine ⟨fun X=>mul_nonneg hc (a.nn X),a.meas.const_mul _,fun n=>?_,fun n=>?_⟩
  · simp_rw [mul_pow]
    exact (a.integ n).const_mul _
  simp_rw [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (a.bound n) (pow_nonneg hc _)


end UV.CriticalWilson
