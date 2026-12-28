import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboObserve

/-! Every normalized transverse polarization, including the first nonzero momentum of arbitrarily large tori, is measured on the unsampled field. -/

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


variable {R a m : ℝ} (hr : 0<R) (hR : 1≤R) (ha : 0<a) (hm : 0<m) (e : ℝ)
    (k : MeanZeroMode) (u : UnitVector V)
def monochrome (k : MeanZeroMode) (u : UnitVector V) : Probe :=
  fun l => if l=k then u.val else 0

theorem monochrome_t (ht : ⟪phaseVector k,u.val⟫=0) : Transverse (monochrome k u) := by
  intro l
  by_cases h : l=k
  · subst l;simpa [monochrome] using ht
  simp [monochrome,h]

theorem mono_price (R : ℝ) :
    Summable (normPrice R (monochrome k u)) ∧
    inverseMaxwell R (monochrome k u)=1/‖momentum R k‖^2 := by
  have h (l) (hl : l≠k) : normPrice R (monochrome k u) l=0 :=
    by simp [normPrice,monochrome,hl]
  have ht := hasSum_single k h
  exact ⟨ht.summable,ht.tsum_eq.trans (by simp [monochrome,normPrice,u.property])⟩

include hR in
theorem mode_susceptibility (ht : ⟪phaseVector k,u.val⟫=0) :
    susceptibility hr ha m e (monochrome k u) =
    variance (commonGaussian 4) (exactWeight hr ha e m)
      (fun X => ⟪u.val,boundary R k X⟫) := by
  have h := full_readout (m:=m) hr hR ha e (monochrome_t k u ht) (mono_price k u R).1
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({k}:Finset MeanZeroMode)] with s hs
  have hk : k∈s := hs (Finset.mem_singleton_self _)
  congr 1
  funext X
  rw [Finset.sum_eq_single_of_mem k hk]
  · simp [monochrome]
  · intro j _ hj
    simp [monochrome,hj]

include hR
theorem mode_bound (ht : ⟪phaseVector k,u.val⟫=0) :
    Between (coefficient a hm*e^2) (1/‖momentum R k‖^2)
      (variance (commonGaussian 4) (exactWeight hr ha e m)
        (fun X => ⟪u.val,boundary R k X⟫)) := by
  rw [←mode_susceptibility (m:=m) hr hR ha e k u ht,← (mono_price k u R).2]
  exact uniform_form hr hR ha hm e (mono_price k u R).1

theorem first_mode (hk : latticeFrequency k=1) (ht : ⟪phaseVector k,u.val⟫=0) :
    Between (coefficient a hm*e^2) (R^2)
      (variance (commonGaussian 4) (exactWeight hr ha e m)
        (fun X => ⟪u.val,boundary R k X⟫)) := by
  simpa only [momentum_norm hr,hk,one_div,inv_pow,inv_inv] using
    mode_bound hr hR ha hm e k u ht

end UV.SlabPhoton.Harmonics
