import UV.CriticalWilsonJointLimit
import UV.CriticalWilsonAtZero

/-! The full and truncated laws include the original radial probability density. Integrate the joint limit before or after taking the Maxwell average, with only the subcritical free-determinant bound. -/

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

theorem origin_integrable (gap : 2*B.α < G.d-1) (h : Insert J) (n : ℕ) :
    B.Absolute v w G J n 0 := by
  have a : Integrable (B.integrand v w G J n 0) totalLaw := by
    have ht : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have he : B.integrand v w G J n 0 = (n.factorial:ℝ) • B.sampleFull v w G J n := by
      funext z
      exact (smul_inv_smul₀ ht _).symm
    rw [he]
    exact (B.sampleFull_int v w G gap h n).smul _
  refine ⟨a,?_,?_⟩
  · simp_rw [B.radial_order v w G h]
    exact a.integral_prod_left
  simp only [derivative,native,B.radial_order v w G h]
  exact (integral_prod (B.integrand v w G J n 0) a).symm

theorem sampleFull_integral (J : Sample → ℂ) (n : ℕ) :
    (∫ z, B.sampleFull v w G J n z ∂totalLaw) = B.jet v w G J n := by
  simp only [sampleFull,jet,native,integral_smul]

theorem simultaneous_average (gap : 2*B.α < G.d-1) (h : Insert J) (n : ℕ) :
    Tendsto (fun i => ∫ z, B.sampleBox v w G J n i z ∂totalLaw)
      atTop (𝓝 (B.jet v w G J n)) := by
  obtain ⟨W,hi,hb⟩ := B.common_price v w G gap h n
  rw [← B.sampleFull_integral]
  exact tendsto_integral_filter_of_dominated_convergence W
    (.of_forall fun i => (B.sampleBox_meas v w G h n i).aestronglyMeasurable)
    (.of_forall fun i => ae_of_all _ (hb i)) hi
    (ae_of_all _ (B.sample_limit v w G J n))

end UV.CriticalWilson.Chords
