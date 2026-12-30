import UV.CriticalWilsonJointMeasurable
import UV.CriticalWilsonJointWeight

/-! A common integrable bound on the product of the radial and Maxwell spaces. This works before either expectation and permits correlated square-integrable insertions. -/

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

theorem common_price (gap : 2*B.α < G.d-1) (h : Insert J) (n : ℕ) :
    ∃ W : Z → ℝ, Integrable W totalLaw ∧
      ∀ i z, ‖B.sampleBox v w G J n i z‖ ≤ W z := by
  obtain ⟨C,hC,hc⟩ := B.finite_price v w n
  let a := C * (chartCost B.D B.s)^(n*n)
  let U := B.radialCost G n
  let V₀ := fun X => chordSize X^(n*n) * ‖J X‖
  have hv : Integrable V₀ μ := (initial_budget.weight h (n*n)).1
  have hu : Integrable U ν := B.radialCost_int G gap n
  refine ⟨fun z => a * (U z.1 * V₀ z.2),(hu.mul_prod hv).const_mul a,?_⟩
  rintro ⟨q,p⟩ ⟨r,X⟩
  let Y := truncate (symmetricModes p) X
  have ht := hc r Y q
  have hs := B.pos r
  have hd := zero_le_one.trans (B.det_one r 0 0)
  have he : ‖response (B.boxSource v w r (spinBox q) Y) n‖ ≤
      C * B.det r 0 0 * ((B.σ r)^(6*n))⁻¹ * (B.held r X).M^(n*n) :=
    ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (B.held r Y).hm
      (B.held_shrink r _ X) _) (by positivity))
  simp only [sampleBox,norm_smul,norm_mul,Real.norm_of_nonneg (rho_nn G r)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (norm_nonneg (J X))) (rho_nn G r)).trans_eq ?_
  simp only [a,U,V₀,radialCost,held,FlatPhoton.size,mul_pow]
  ring

theorem sampleBox_int (gap : 2*B.α < G.d-1) (h : Insert J) (n : ℕ) (i : Boxes) :
    Integrable (B.sampleBox v w G J n i) totalLaw := by
  obtain ⟨_,hi,hb⟩ := B.common_price v w G gap h n
  exact hi.mono' (B.sampleBox_meas v w G h n i).aestronglyMeasurable (ae_of_all _ (hb i))

end UV.CriticalWilson.Chords
