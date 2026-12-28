import UV.ZeroWickPacket
import UV.ZeroSpinBox
import UV.ZeroProbeWindow
import UV.ZeroElectricDivision

/-! Evaluate the finite signed loops and open chains, then take the
two cofinal unrestricted Fourier sums. All Wick words are on one
Maxwell probability. Boundary occurrences remain undamped. -/

noncomputable section
open MeasureTheory Filter Matrix UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders
open UV.SectorPlane UV.CellSpectrum UV.NextCurvatureLaw UV.ResumeCurvatureDistributions
open UV.WilsonCharge UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Topology
namespace UV.HeatLinkMaxwell

set_option maxHeartbeats 1800000

variable (a m s : ℝ) {n : ℕ} (v w : Fin n → SpinSpace periodBasis)
  (φ : Fin 4 → SchwartzTest) (k l : ℕ) (q : Finset TorusMode) (S : Finset MeanZeroMode)

def finitePacket (ω : Sample) := packet m a (carriers maxwellFrame q)
  (axisOf S) (waveOf S) (attenuated S a s ω)
  (spinBorderRows maxwellFrame q v) (columns maxwellFrame q w) l

theorem packet_form :
    Expansion (coordinate S) (fun ω => finitePacket a m s v w l q S ω * boundaryRead φ S ω ^ k) := by
  have h (i) : Expansion (coordinate S) (fun ω => attenuated S a s ω i) := by
    let c := ((s * Real.exp (-a * ‖(waveOf S i:OSFourSpace)‖):ℝ):ℂ)
    refine expansion_eq (expansion_mul (expansion_constant _ c) (expansion_slot (coordinate S) i))
      (fun X hx => ?_)
    simp only [attenuated,c,sample,if_pos hx]
  exact expansion_mul (expand_packet (a:=attenuated S a s) h a (axisOf S) (waveOf S)
    (carriers maxwellFrame q) m (spinBorderRows maxwellFrame q v) (columns maxwellFrame q w) l)
    (expansion_pow (boundary_expansion φ S) k)

def graphWindow : Windows := fun Q R =>
  freeScalar maxwellFrame Q m a *
    contraction (pairValue R) (packet_form a m s v w φ k l Q R).choose

theorem packet_average :
    graphWindow a m s v w φ k l q S =
      freeScalar maxwellFrame q m a *
        ∫ ω, finitePacket a m s v w l q S ω * boundaryRead φ S ω ^ k ∂commonGaussian 4 := by
  have he := (evaluate_form (letter_law S) _ (packet_form a m s v w φ k l q S).choose_spec).2
  exact congrArg (freeScalar maxwellFrame q m a * ·) he.symm

variable {a m} (ha : 0 < a) (hm : 0 < m)

include hm in
theorem packet_sample (ω : Sample) :
    response (cutSource ha s m v w (spinBox q) (truncate (symmetricModes S) ω)) l =
      freeScalar maxwellFrame q m a * finitePacket a m s v w l q S ω :=
  spin_packet maxwellFrame q ha (fieldBound ha s (truncate (symmetricModes S) ω))
    (field_periodic s a _) v w hm _ _ _ (signed_field S ha s ω) l

include hm in
theorem graph_transverse (hφ : FiniteTest φ) :
    Tendsto (graphWindow a m s v w φ k l q) atTop
      (𝓝 (sectionMean ha s m v w φ k 0 l (spinBox q) id)) := by
  apply ((transverse_exhaustion ha s m v w (spinBox q) l φ k 0).comp symmetric_cofinal).congr'
  filter_upwards [boundary_eventual φ hφ] with R hR
  rw [Function.comp_apply,packet_average,←integral_const_mul]
  unfold sectionMean
  apply integral_congr_ae
  filter_upwards with ω
  rw [packet_sample s v w l q R ha hm,hR]
  simp only [insertion,zero_mul,Complex.exp_zero,mul_one,mul_assoc]

variable {I : Type} [DecidableEq I] (d : HilbertBasis I ℂ (ChiralSpace periodBasis))

theorem graph_charged (hφ : FiniteTest φ) :
    Tendsto (fun Q => limUnder atTop (graphWindow a m s v w φ k l Q)) atTop
      (𝓝 (response (electricNumerator ha s v w φ k 0 d hm) l)) := by
  simp_rw [fun Q => (graph_transverse s v w φ k l Q ha hm hφ).limUnder_eq]
  exact (charged_exhaustion ha s v w φ k 0 l d hm).comp spin_exhaust

theorem graph_exhaustion (hφ : FiniteTest φ) :
    exhaust (graphWindow a m s v w φ k l) =
      response (electricNumerator ha s v w φ k 0 d hm) l :=
  (graph_charged s v w φ k l ha hm d hφ).limUnder_eq

end UV.HeatLinkMaxwell