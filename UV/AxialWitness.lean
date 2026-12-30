import UV.AxialSurface

/-! A continuous nonzero boundary functional detects at least one mode of every complete neutral eigenbasis. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

variable {α β : Type} {a : ℝ}


def witness : RealRadialL2 →ₗ[ℝ] ℝ where
  toFun x := ∫ r,tested x r ∂μ
  map_add' x y := by
    rw [←integral_add (tested_int x) (tested_int y)]
    apply integral_congr_ae
    filter_upwards with r
    simp only [tested,←neutralGreenRow_pair,inner_add_right,mul_add]
  map_smul' c x := by
    rw [RingHom.id_apply,←integral_smul]
    apply integral_congr_ae
    filter_upwards with r
    simp only [tested,←neutralGreenRow_pair,real_inner_smul_right,smul_eq_mul,mul_left_comm]

theorem witness_cont : Continuous witness := by
  obtain ⟨C,_,h⟩ := tested_cap
  exact (witness.mkContinuous C (by
    intro x
    change ‖∫ r,tested x r ∂μ‖ ≤ _
    have he : ∀ᵐ r ∂μ,‖tested x r‖≤C*‖x‖ := (ae_restrict_mem measurableSet_Ioc).mono
      fun _ hr => h x _ hr
    simpa [radialMeasure,volume_Ioc] using norm_integral_le_of_norm_le_const he)).continuous

theorem circle_positive {f : ℝ → ℝ} (hi : Integrable f μ)
    (h : ∀ᵐ r ∂μ,0<f r) : 0<∫ r,f r ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae (h.mono fun _ hr => hr.le) hi).mpr
  exact (show 0<μ univ by simp [radialMeasure,volume_Ioc]).trans_le (measure_mono_ae
    (h.mono fun _ hr _ => hr.ne'))

theorem witness_active : ∃ x,0<witness x := by
  let x := regularRadial (fun _ => (1:ℝ)) continuous_const
  refine ⟨x,circle_positive (tested_int x) ?_⟩
  filter_upwards [circle_ae] with r hr
  have h := collarDepth_in_positive_halfline hr
  apply mul_pos (mul_pos (pow_pos hr.1 2) h)
  change 0<∫ s,neutralKernel r s*x s ∂μ
  have hm : Measurable (fun s => neutralKernel r s) :=
    neutralKernel_measurable.comp (measurable_const.prodMk measurable_id')
  refine circle_positive ?_ ?_
  · apply ((Lp.memLp x).integrable (by norm_num)).norm.mono'
      (hm.mul (Lp.stronglyMeasurable x).measurable).aestronglyMeasurable
    filter_upwards with s
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (neutralKernel_bound _ _)
  filter_upwards [circle_ae,regularRadial_coe (fun _ => (1:ℝ)) continuous_const] with s hs hx
  rw [show x s=1 from hx,neutralKernel,if_pos ⟨Ioo_subset_Ioc_self hr,Ioo_subset_Ioc_self hs⟩,
    ←K_zero hr.1 hs.1,K,profile,if_pos rfl,mul_one]
  exact mul_pos (mul_pos (pow_pos hr.1 2) (pow_pos hs.1 2))
    (lt_min h (collarDepth_in_positive_halfline hs))

theorem active_index (B : Channel 0) : ∃ i,witness (B.basis i) ≠ 0 := by
  obtain ⟨x,hx⟩ := witness_active
  by_contra! h
  let L : RealRadialL2 →L[ℝ] ℝ := ⟨witness,witness_cont⟩
  have he : HasSum (fun _ : B.index => (0:ℝ)) (witness x) := by
    have hh := (B.basis.hasSum_repr x).mapL L
    have hz (i) : L (B.basis i)=0 := h i
    simpa only [map_smul,hz,smul_zero] using hh
  exact hx.ne' (he.unique hasSum_zero)

end UV.AxialGreen
