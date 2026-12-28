import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboProbe

/-! The L² observable is the limit of readings of the actual unsampled boundary Fourier coefficients. Centering is with respect to the tilted expectation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R a m : ℝ} (hr : 0<R) (hR : 1≤R) (ha : 0<a) (hm : 0<m) (e : ℝ) {f : Probe}
def rectangle (s : Finset MeanZeroMode) := s ×ˢ (Finset.univ : Finset (Fin 2 × Fin 4))
def blockRead (R : ℝ) (f : Probe) (s : Finset MeanZeroMode) :=
  ∑ i∈rectangle s, summand normalized_law (probeSlots R f) i

theorem rectangle_grows : Tendsto rectangle atTop atTop := by
  classical
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs
  intro i hi
  exact Finset.mem_product.mpr ⟨hs (Finset.mem_image_of_mem Prod.fst hi),Finset.mem_univ _⟩

theorem identify_test (R : ℝ) (ht : Transverse f) (s : Finset MeanZeroMode) :
    ⇑(blockRead R f s) =ᵐ[commonGaussian 4]
      fun X => ∑ k∈s,⟪f k,boundary R k X⟫ := by
  apply (partial_ae normalized_law (probeSlots R f) (rectangle s)).trans
  refine ae_of_all _ fun X => ?_
  simp only [cylinder,rectangle,Finset.sum_product,projected_read ht]

include hr in
theorem physical_observable (hf : Summable (normPrice R f)) :
    Tendsto (blockRead R f) atTop (𝓝 (smeared R f)) :=
  (summand_summable normalized_law _ (gaussian_price hr hf).1).hasSum.comp rectangle_grows

def susceptibility (hr : 0<R) (ha : 0<a) (m e : ℝ) (f : Probe) :=
  variance (commonGaussian 4) (exactWeight hr ha e m) (smeared R f)

include hR in
theorem full_readout (ht : Transverse f) (hf : Summable (normPrice R f)) :
    Tendsto (fun s => variance (commonGaussian 4) (exactWeight hr ha e m)
      (fun X => ∑ k∈s,⟪f k,boundary R k X⟫)) atTop (𝓝 (susceptibility hr ha m e f)) := by
  have h := (variance_cont (actual_meas hr hR ha e m) (exact_dom hr ha e m)).tendsto
    (smeared R f)
  exact (h.comp (physical_observable hr hf)).congr
    (fun s => variance_ae _ (identify_test R ht s))

include hR in
theorem uniform_form (hf : Summable (normPrice R f)) :
    Between (coefficient a hm*e^2) (inverseMaxwell R f) (susceptibility hr ha m e f) := by
  obtain ⟨hs,he⟩ := gaussian_price hr hf
  rw [←he]
  exact comparison hr hR ha hm e _ hs

end UV.SlabPhoton.Harmonics
