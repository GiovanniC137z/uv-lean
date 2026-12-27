import UV.ZeroGraphWindows
import UV.ZeroProbeSeries

/-! The Taylor coefficients of the actual normalized heat-link
source are full Fourier sums of the signed Wick expansion. Electric
charge is real. Entire summation is used only for external photons. -/

noncomputable section
open MeasureTheory UV.NextCurvatureLaw UV.HeatLinkMarks UV.CellSpectrum
open UV.ResumeCurvatureDistributions UV.ExtendCurvaturePotential
namespace UV.HeatLinkMaxwell

variable {I : Type} [DecidableEq I] (d : HilbertBasis I ℂ (ChiralSpace periodBasis))
    {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (s : ℝ) {n : ℕ}
    (v w : Fin n → SpinSpace periodBasis) (φ : Fin 4 → SchwartzTest) (hφ : FiniteTest φ)

def graphCoefficient (a m : ℝ) (k l : ℕ) := exhaust (graphWindow a m s v w φ k l)

def insertedGraphs (a m : ℝ) (t : ℂ) (l : ℕ) :=
  ∑' k : ℕ, (k.factorial:ℂ)⁻¹ * (t^k * graphCoefficient s v w φ a m k l)

def vacuumGraphs (a m : ℝ) := graphCoefficient s (n:=0) Fin.elim0 Fin.elim0 φ a m 0

include hφ

include hm in
theorem vacuum_identification :
    vacuumGraphs s φ a m = response (fun e => (fixedPartition d ha s e m : ℂ)) := by
  funext r
  rw [vacuumGraphs,graphCoefficient,graph_exhaustion _ _ _ _ _ _ ha hm d hφ,
    electric_partition d ha hm]

include d ha hm in
theorem vacuum_zero :
    vacuumGraphs s φ a m 0 ≠ 0 := by
  rw [vacuum_identification d ha hm s φ hφ]
  simpa only [response,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one] using
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (fixed_partition d ha hm s 0).2.1).ne'

theorem graph_probe_sum (t : ℂ) (l : ℕ) :
    HasSum (fun k : ℕ => (k.factorial:ℂ)⁻¹ * (t^k * graphCoefficient s v w φ a m k l))
      (response (electricNumerator ha s v w φ 0 t d hm) l) := by
  simp_rw [graphCoefficient,fun k => graph_exhaustion s v w φ k l ha hm d hφ]
  exact probe_series d ha hm s v w φ l t

theorem mixed_graph_orders (k l : ℕ) :
    response (fun e => iteratedDeriv k (fixedSource d ha hm s e v w φ) 0) l =
      divideSeries (graphCoefficient s v w φ a m k) (vacuumGraphs s φ a m) l := by
  have he : graphCoefficient s v w φ a m k =
      response (electricNumerator ha s v w φ k 0 d hm) :=
    funext fun r => graph_exhaustion s v w φ k r ha hm d hφ
  rw [he,vacuum_identification d ha hm s φ hφ]
  exact electric_division d ha hm s v w φ k 0 l

theorem electromagnetic_orders (t : ℂ) (l : ℕ) :
    response (fun e => fixedSource d ha hm s e v w φ t) l =
      divideSeries (insertedGraphs s v w φ a m t) (vacuumGraphs s φ a m) l := by
  have he : insertedGraphs s v w φ a m t =
      response (electricNumerator ha s v w φ 0 t d hm) :=
    funext fun r => (graph_probe_sum d ha hm s v w φ hφ t r).tsum_eq
  rw [he,vacuum_identification d ha hm s φ hφ]
  simpa only [iteratedDeriv_zero] using electric_division d ha hm s v w φ 0 t l

end UV.HeatLinkMaxwell