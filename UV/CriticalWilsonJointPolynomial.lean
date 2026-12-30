import UV.CriticalWilsonAtZero

/-! The polynomial truncation of the external amplitude converges jointly with its argument. The two finite sets can grow at unrelated rates. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.JointSource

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
open UV.ResumeCurvatureRawBounds UV.ContinueCurvatureGaussian UV.HeatLinkProbe
local notation "Slot" => ModeSlot 4

abbrev Parts := Finset MeanZeroMode × Finset ℕ

theorem poly_joint {z : Finset MeanZeroMode → ℂ} {C : ℝ} {a : ℂ}
    (hz : Tendsto z atTop (𝓝 a)) (hb : ∀ S, ‖z S‖ ≤ C) :
    Tendsto (fun i : Parts => pol (z i.1) i.2) atTop (𝓝 (Complex.exp a)) := by
  let f (i : Parts) (n : ℕ) := if n ∈ i.2 then z i.1 ^ n / (n.factorial:ℂ) else 0
  let g (n : ℕ) := a ^ n / (n.factorial:ℂ)
  have hs : HasSum (fun n : ℕ => C^n / (n.factorial:ℝ)) (exp C) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ C
  have hg : HasSum g (Complex.exp a) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ℂ a
  have he (i : Parts) : pol (z i.1) i.2 = ∑' n, f i n := by
    rw [tsum_eq_sum (s:=i.2) (fun n hn => if_neg hn)]
    exact Finset.sum_congr rfl fun _ hn => (if_pos hn).symm
  simp_rw [he,←hg.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence hs.summable (fun n => ?_)
    (.of_forall fun i n => ?_)
  · rw [←prod_atTop_atTop_eq]
    apply (((hz.comp tendsto_fst).pow n).div_const _).congr'
    filter_upwards [tendsto_snd.eventually (eventually_ge_atTop ({n}:Finset ℕ))] with i hi
    exact (if_pos (Finset.singleton_subset_iff.mp hi)).symm
  unfold f
  split
  · rw [norm_div,norm_pow,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb _) n) (by positivity)
  rw [norm_zero]
  have hp := (norm_nonneg (z ∅)).trans (hb ∅)
  positivity

theorem poly_fourier {D : ChordFrame} {J : Sample → ℂ} (h : Fourier D J) (p : ℂ) (S : Finset ℕ) :
    Fourier D (fun X => pol (p*J X) S) := by
  simp only [pol,div_eq_mul_inv]
  exact Fourier.sum S (f:=fun n X => (p*J X)^n*(n.factorial:ℂ)⁻¹)
    (fun n _ => (((fixed_one D p).mul h).pow n).mul (fixed_one D _))

end UV.CriticalWilson.JointSource
