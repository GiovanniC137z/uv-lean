import UV.CriticalWilsonJointEnvelope

/-! The sample-level coefficients converge in L¹ on the joint space, independently of the relative growth of the finite mode sets. The original L² test is kept in every section. -/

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

def sampleFull (J : Sample → ℂ) (n : ℕ) (z : Z) :=
  (n.factorial:ℝ)⁻¹ • B.integrand v w G J n 0 z

theorem sample_limit (J : Sample → ℂ) (n : ℕ) (z : Z) :
    Tendsto (fun i => B.sampleBox v w G J n i z) atTop (𝓝 (B.sampleFull v w G J n z)) := by
  have h := B.simultaneous_sections v w z.1 charged_cofinal photon_cofinal n z.2 0
  have hh := (((h.div_const (n.factorial:ℂ)).mul_const (J z.2)).const_smul (G.rho z.1))
  simp only [sampleBox,sampleFull,response,integrand,priced,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv]
  convert hh using 2
  simp only [Complex.real_smul,div_eq_mul_inv]
  ring

theorem sampleFull_meas (h : Insert J) (n : ℕ) :
    Measurable (B.sampleFull v w G J n) :=
  (B.integrand_meas v w G h n 0).const_smul _

theorem sampleFull_int (gap : 2*B.α < G.d-1) (h : Insert J) (n : ℕ) :
    Integrable (B.sampleFull v w G J n) totalLaw := by
  obtain ⟨_,hi,hb⟩ := B.common_price v w G gap h n
  exact hi.mono' (B.sampleFull_meas v w G h n).aestronglyMeasurable
    (ae_of_all _ (fun z => le_of_tendsto'
      (B.sample_limit v w G J n z).norm (fun i => hb i z)))

theorem sample_L1 (gap : 2*B.α < G.d-1) (h : Insert J) (n : ℕ) :
    Tendsto (fun i => ∫ z, ‖B.sampleBox v w G J n i z - B.sampleFull v w G J n z‖ ∂totalLaw)
      atTop (𝓝 0) := by
  obtain ⟨W,hi,hb⟩ := B.common_price v w G gap h n
  let T := B.sampleFull v w G J n
  rw [←integral_zero («μ»:=totalLaw) (G:=ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => W z + ‖T z‖)
    (.of_forall fun i => ((B.sampleBox_meas v w G h n i).sub
      (B.sampleFull_meas v w G h n)).norm.aestronglyMeasurable)
    (.of_forall fun i => ae_of_all _ fun z => ?_)
    (hi.add (B.sampleFull_int v w G gap h n).norm) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le ..).trans (add_le_add (hb i z) le_rfl)
  · simpa using ((B.sample_limit v w G J n z).sub_const (B.sampleFull v w G J n z)).norm

end UV.CriticalWilson.Chords
