import UV.LockedEffective
import UV.Holomorphy

/-! The absolutely convergent effective block is the continuation
of the Euclidean integral in the whole direct half-plane. -/
noncomputable section
open MeasureTheory Set Filter Metric
namespace UV.SectorPlane.Effective

theorem gap_lower {m x B : ℝ} {z : ℂ} (hx : x ∈ Icc (0:ℝ) 1) (hz : z.re ≤ B) :
    m^2-max 0 B/4 ≤ (gap m z x).re := by
  have hn := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hm : 0 ≤ max 0 B := le_max_left _ _
  simp [gap,pow_two]
  nlinarith [mul_le_mul_of_nonneg_left (hz.trans (le_max_right 0 B)) hn,
    mul_nonneg (sq_nonneg (x-1/2)) hm]

theorem domain {m : ℝ} (hm : 0 < m) (z : ℂ) :
    (∀ x ∈ Icc (0:ℝ) 1, 0 < (gap m z x).re) ↔ z.re < 4*m^2 := by
  constructor
  · intro h
    have he := h (1/2) (by constructor <;> norm_num)
    simp [gap,pow_two] at he
    nlinarith
  · intro h x hx
    have hl : max 0 z.re < 4*m^2 := max_lt (by positivity) h
    exact lt_of_lt_of_le (by linarith) (gap_lower hx (le_refl z.re))

theorem holomorphic {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    AnalyticOnNhd ℂ (block a m) {z : ℂ | z.re < 4*m^2} := by
  let Ω := {z : ℂ | z.re < 4*m^2}
  let μ := (volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))
  let F := fun z (p : ℝ × ℝ) => weight a m z p.1 p.2
  have hopen : IsOpen Ω := isOpen_lt Complex.continuous_re continuous_const
  have hi : ∀ z ∈ Ω, Integrable (F z) μ :=
    fun z hz => (absolute ha ((domain hm z).mpr hz)).2
  have hd : DifferentiableOn ℂ (fun z => ∫ p, F z p ∂μ) Ω := by
    apply holomorphy_from_local_graph_majorants hopen (fun z hz => (hi z hz).aestronglyMeasurable)
    · exact Eventually.of_forall fun p => by unfold F weight gap; fun_prop
    intro c hc
    let R := (4*m^2-c.re)/2
    have hr : 0 < R := half_pos (sub_pos.mpr (show c.re < 4*m^2 from hc))
    have hu : c.re+R < 4*m^2 := by unfold R at *; linarith
    have hz : ∀ z ∈ ball c R, z.re ≤ c.re+R := by
      intro z h
      rw [mem_ball,dist_eq_norm] at h
      have h' := (Complex.re_le_norm (z-c)).trans h.le
      rw [Complex.sub_re] at h'
      linarith
    have hl : max 0 (c.re+R) < 4*m^2 := max_lt (by positivity) hu
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine ⟨R,hr,fun z h => (hz z h).trans_lt hu,_,
      (envelope_integrable ha (show 0 < m^2-max 0 (c.re+R)/4 by linarith)).comp_snd _,?_⟩
    unfold μ
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hp hq
    exact fun z h => estimate (gap_lower (Ioc_subset_Icc_self hq) (hz z h)) (le_of_lt hp)
  apply DifferentiableOn.analyticOnNhd _ hopen
  apply (hd.const_mul ((8*Real.pi^2:ℝ)⁻¹:ℂ)).congr
  intro z hz
  rw [block,integral_prod _ (hi z hz)]

theorem euclidean {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (P : ScalarMomentum) :
    block a m (-(‖P‖:ℂ)^2) = (effectiveBlockEuclidean a m P:ℂ) := by
  rw [block,effectiveBlockEuclidean_J ha hm,intervalIntegral.integral_of_le zero_le_one]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,←integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with u
  simp only [weight,gap,same_radial,Complex.ofReal_mul,Complex.ofReal_exp]
  push_cast
  rw [mul_neg,sub_neg_eq_add]
  ring

end UV.SectorPlane.Effective
