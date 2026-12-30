import UV.CriticalWilsonJointDivision

/-! Vary the external insertions on an independent directed set. A single integrable majorant suffices for all pairs of internal mode sets and all external approximants. -/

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

variable {ι : Type} [Preorder ι] [(atTop : Filter ι).IsCountablyGenerated]
variable (P : ι → Sample → ℂ) (U : Sample → ℝ) (f : ∀ i, Fourier B.D (P i))
  (u : Moment U) (p : ∀ i X, ‖P i X‖ ≤ U X)
  (k : ∀ X, Tendsto (fun i => P i X) atTop (𝓝 (J X)))

omit [(atTop : Filter ι).IsCountablyGenerated] in
include k in
theorem sampleBox_variable (n : ℕ) (z : Z) :
    Tendsto (fun i : Boxes × ι => B.sampleBox v w G (P i.2) n i.1 z)
      atTop (𝓝 (B.sampleFull v w G J n z)) := by
  rw [←prod_atTop_atTop_eq]
  have h := ((B.sample_limit v w G (fun _ => 1) n z).comp (tendsto_fst
    (g:=(atTop : Filter ι)))).mul ((k z.2).comp tendsto_snd)
  simpa only [Function.comp_def,sampleBox,sampleFull,integrand,priced,mul_one,smul_mul_assoc] using h

include f u p k in
theorem variable_average (gap : 2*B.α < G.d-1) (n : ℕ) :
    Tendsto (fun i : Boxes × ι => ∫ z, B.sampleBox v w G (P i.2) n i.1 z ∂totalLaw)
      atTop (𝓝 (B.jet v w G J n)) := by
  obtain ⟨W,hi,hb⟩ := B.common_price v w G gap u.insert n
  rw [← B.sampleFull_integral]
  refine tendsto_integral_filter_of_dominated_convergence W
    (.of_forall fun i => (B.sampleBox_meas v w G (f i.2).insert n i.1).aestronglyMeasurable)
    (.of_forall fun i => ae_of_all _ fun z => ?_) hi
    (ae_of_all _ (B.sampleBox_variable v w G P k n))
  refine le_trans ?_ (hb i.1 z)
  simp only [sampleBox,norm_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (u.nn _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (p i.2 z.2) (norm_nonneg _)) (norm_nonneg _)

include u p k in
theorem variable_limit (gap : 2*B.α < G.d-1) (n : ℕ) :
    Tendsto (fun i : Boxes × ι => B.compressed v w G (f i.2) i.1 n)
      atTop (𝓝 (B.jet v w G J n)) ∧
    Tendsto (fun i : Boxes × ι => B.dividedBox v w G (f i.2) i.1 n)
      atTop (𝓝 (B.quotientJet v w G J n)) := by
  have h (r : ℕ) : Tendsto (fun i : Boxes × ι => B.compressed v w G (f i.2) i.1 r)
      atTop (𝓝 (B.jet v w G J r)) := by
    refine (B.variable_average v w G P U f u p k gap r).congr' (.of_forall fun i => ?_)
    exact (B.compressed_eq v w G (f i.2) gap i.1 r).symm
  refine ⟨h n, simultaneous_division (A:=fun i : Boxes × ι => B.compressed v w G (f i.2) i.1)
    (W:=fun i => B.finiteFree G i.1) h ?_ (B.vjet_ne_zero G gap) n⟩
  intro r
  rw [←prod_atTop_atTop_eq]
  exact (B.simultaneous_free G gap r).comp tendsto_fst

end UV.CriticalWilson.Chords
