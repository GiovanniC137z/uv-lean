import UV.PairDiracRepairSpaceTests

/-! Angular Plancherel with the physical 2π normalization constructs the entire joint Fourier photon test. No hypothesis of absolute Fourier summability is required. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {f : ℝ → Space} {T : ℝ}

def clippedTest (f : ℝ → Space) (T : ℝ) (j : Site) :=
  (Icc 0 T).indicator (history f j)

def probeMap (f : ℝ → Space) (T : ℝ) (q : Photon) :=
  angular T (clippedTest f T q.1) q.2

theorem clipped_meas (hf : Continuous f) (T : ℝ) (j : Site) :
    Measurable (clippedTest f T j) :=
  (history_cont hf j).measurable.indicator measurableSet_Icc

theorem probe_meas (hf : Continuous f) (T : ℝ) : Measurable (probeMap f T) := by
  apply measurable_from_prod_countable_right
  intro j
  have h : Measurable (fun z : ℝ × ℝ =>
      clippedTest f T j z.2 * openingFourierWave z.1 z.2) :=
    ((clipped_meas hf T j).comp measurable_snd).mul wave_meas
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem photon_parseval (ht : 0≤T) (hf : Continuous f) (j : Site) :
    Integrable (fun u => ‖probeMap f T (j,u)‖^2) ∧
    (∫ u,‖probeMap f T (j,u)‖^2) = 2*π*(∫ t,‖history f j t‖^2 ∂spanTime T) := by
  obtain ⟨C,hC,h⟩ := bounded_history hf T j
  have hb (t : ℝ) : ‖clippedTest f T j t‖ ≤ C := by
    by_cases hx : t∈Icc 0 T
    · rw [clippedTest,Set.indicator_of_mem hx]; exact h _ hx
    rw [clippedTest,Set.indicator_of_notMem hx,norm_zero]; exact hC
  obtain ⟨hi,he⟩ := angular_square ht _ (clipped_meas hf T j) C hb
  refine ⟨hi,he.trans ?_⟩
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=T))] with t ht
  rw [clippedTest,Set.indicator_of_mem (Ioc_subset_Icc_self ht)]

theorem probe_finite (ht : 0≤T) (hf : Continuous f) :
    Integrable (fun q => ‖probeMap f T q‖^2) photonLaw := by
  refine (integrable_prod_iff ((probe_meas hf T).norm.pow_const 2).aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun j => (photon_parseval ht hf j).1,?_⟩
  simp only [Real.norm_of_nonneg (sq_nonneg _),(photon_parseval ht hf _).2]
  exact integrable_count_iff.mpr ((history_sum hf T).mul_left (2*π)).norm

def photonTest (ht : 0≤T) (hf : Continuous f) : Probe :=
  ⟨probeMap f T,probe_meas hf T,probe_finite ht hf⟩

end UV.FixedShell
