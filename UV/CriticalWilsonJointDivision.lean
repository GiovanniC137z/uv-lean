import UV.CriticalWilsonJointVacuum

/-! Division of two varying series commutes with the filter limit at each finite order. The denominator of every finite Wick computation is taken in the same section as the numerator. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Chords

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
open UV.HeatLinkMarks.ElectricOrders
variable (B : Chords) {l : ℕ} (v w : Fin l → SpinSpace B.D.basis)
variable (t : DepthPoint) {J : Sample → ℂ}
variable (G : Ground)
local notation "Z" => (DepthPoint × Sample)
local notation "ν" => (volume : Measure DepthPoint)

theorem simultaneous_division {ι : Type} {f : Filter ι} {A W : ι → ℕ → ℂ} {C R : ℕ → ℂ}
    (h : ∀ n, Tendsto (fun i => A i n) f (𝓝 (C n)))
    (w : ∀ n, Tendsto (fun i => W i n) f (𝓝 (R n))) (z : R 0 ≠ 0) (n : ℕ) :
    Tendsto (fun i => divideSeries (A i) (W i) n) f (𝓝 (divideSeries C R n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    simp only [fun i => divideSeries.eq_1 (A i) (W i) n,divideSeries.eq_1 C R n]
    exact ((h n).sub (tendsto_finset_sum _
      (fun j _ => (ih j.val j.isLt).mul (w _)))).div (w 0) z

variable (h : Fourier B.D J)

def dividedBox (i : Boxes) :=
  divideSeries (B.compressed v w G h i) (B.finiteFree G i)

theorem dividedBox_limit (gap : 2*B.α < G.d-1) (n : ℕ) :
    Tendsto (fun i => B.dividedBox v w G h i n) atTop (𝓝 (B.quotientJet v w G J n)) :=
  simultaneous_division (A:=B.compressed v w G h) (W:=B.finiteFree G)
    (B.compressed_limit v w G h gap) (B.simultaneous_free G gap) (B.vjet_ne_zero G gap) n

theorem simultaneous_quotient (gap : 2*B.α < G.d-1) (n : ℕ) :
    Tendsto (fun i => B.dividedBox v w G h i n)
      atTop (𝓝 (divideSeries (B.bare v w h G) (B.freeSeries G) n)) := by
  have ht := B.dividedBox_limit v w G h gap n
  rw [quotientJet,vjet,B.jet_eq_bare v w G h gap,
    B.jet_eq_bare (l:=0) Fin.elim0 Fin.elim0 G (fixed_one B.D 1) gap] at ht
  exact ht

theorem simultaneous_fixed (a : B.Admitted G) (n : ℕ) (p : B.RegularOrder G n) :
    Tendsto (fun i => B.compressed v w G h i n) atTop (𝓝 (response (B.value v w G J) n)) ∧
    Tendsto (fun i => B.dividedBox v w G h i n) atTop (𝓝 (response (B.normalized v w G J) n)) := by
  obtain ⟨l,r⟩ := B.fixed_coefficients v w G a h n p
  rw [l,r]
  exact ⟨B.simultaneous_bare v w G h (B.graph_gap G a) n,
    B.simultaneous_quotient v w G h (B.graph_gap G a) n⟩

end UV.CriticalWilson.Chords
