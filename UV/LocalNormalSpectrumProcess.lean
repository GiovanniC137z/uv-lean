import UV.LocalNormalSpectrumSection
import UV.LocalNormalSpectrumExtensive

/-! One Gaussian process on all of Euclidean space-time. Each fixed-time restriction is a wave on the same white probability space, with the same uniform moment constants. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}
open UV.SlabPhoton UV.SlabPhoton.Vacuum UV.OpticalMoment.SlabOrder ProbabilityTheory
variable {I J : Type}

theorem countable_ambient {I : Type} (b : HilbertBasis I ℝ Ambient) : Countable I := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : IsSeparable joint := isSeparable_of_sigmaFinite _
  exact OpticalMoment.SlabOrder.real_basis_countable b

variable (H : Packet h) (m : 0 < M) (b : HilbertBasis I ℝ Ambient)

structure Process where
  X : (ℝ × S) × (I → ℝ) → ℝ
  meas : Measurable X
  version : ∀ z, ⇑(fieldVar b (atPoint H m z)) =ᵐ[white I] fun u => X (z,u)

theorem has_process : Nonempty (Process H m b) := by
  letI := countable_ambient b
  have r (i : I) : Continuous (fun z => coord b (atPoint H m z) i) :=
    continuous_const.inner (point_cont H m)
  obtain ⟨X,g,d⟩ := measure_process b (atPoint H m) (fun i => (r i).measurable)
  exact ⟨X,g,d⟩

namespace Process
variable {H m b} (A : Process H m b)

def sectionAt (t : ℝ) : Wave H m b where
  lift := sectionMap m t
  X z := A.X ((t,z.1),z.2)
  meas := A.meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  version x := by
    rw [section_state]
    exact A.version (t,x)

def readings (t : J → ℝ) (x : J → S) (u : I → ℝ) := fun j => A.X ((t j,x j),u)

theorem readings_meas (t : J → ℝ) (x : J → S) : Measurable (A.readings t x) :=
  measurable_pi_lambda _ fun _ => A.meas.comp (measurable_const.prodMk measurable_id)

theorem readings_law [Fintype J] (t : J → ℝ) (x : J → S) :
    (white I).map (A.readings t x) =
    (white I).map (vector b (fun j => point H m (t j) (x j))) := by
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr fun j => A.version (t j,x j)] with u hu
  exact funext fun j => (hu j).symm

end Process

end UV.LocalNormal.Spectrum
