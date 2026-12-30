import UV.ShapeGrowth

/-! Vacuum concentration with a common radial law in a growing physical box. Every exponential-in-volume tail test vanishes, while inverse moments escape to infinity. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.FixedShape
local notation "V" => OSFourSpace
variable {a m δ σ : ℝ}



variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {d : ι → ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
  {b : NormalReciprocalBasis} {c : ι → NormalReciprocalBasis}

def freeWeight (c : NormalReciprocalBasis) (m α r : ℝ) := exp (powerLog c m α r)
def freeMass (μ : Measure ℝ) (c : NormalReciprocalBasis) (m α : ℝ) :=
  ∫ r,freeWeight c m α r ∂μ
def upperTail (μ : Measure ℝ) (c : NormalReciprocalBasis) (m α η : ℝ) :=
  (∫ r in Ici η, freeWeight c m α r ∂μ) / freeMass μ c m α

structure Common (μ : Measure ℝ) (m α : ℝ) (b : NormalReciprocalBasis)
    (c : ι → NormalReciprocalBasis) (d : ι → ℝ) (l : Filter ι) : Prop where
  hm : 0<m
  ha : 0<α
  hd : Tendsto d l (𝓝[>] 0)
  hc : ∀ᶠ i in l, ∀ j,c i j=d i • b j
  tip : ∀ η ∈ Ioo (0:ℝ) 1, 0<μ.real (Icc (η/2) η)
  positive : ∀ᵐ r ∂μ, 0 < r
  finite : ∀ i, Integrable (freeWeight (c i) m α) μ

variable (H : Common μ m α b c d l)
include H

omit [l.IsCountablyGenerated] in
theorem Common.mass_pos (i : ι) : 0<freeMass μ (c i) m α := by
  have h (r : ℝ) : 0<freeWeight (c i) m α r := exp_pos _
  apply (integral_pos_iff_support_of_nonneg_ae (.of_forall fun r => (h r).le)
    (H.finite i)).mpr
  rw [show Function.support (freeWeight (c i) m α)=univ from
    eq_univ_of_forall fun r => (h r).ne']
  simp

theorem Common.infinite :
    Tendsto (fun i => log (freeMass μ (c i) m α) / physical b (d i)) l atTop := by
  apply tendsto_atTop.mpr
  intro y
  obtain ⟨η,hy,hη⟩ := (((bulk_diverges H.hm H.ha).eventually_gt_atTop y).and
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact (normalization_lower b c H.hd H.hc μ H.hm H.ha hη.1 (H.tip _ hη) H.finite y hy).mono
    fun _ hi => hi.le

omit [l.IsCountablyGenerated] in
theorem Common.tail_bound (i : ι) {η : ℝ} (he : 0<η) :
    upperTail μ (c i) m α η ≤ freeWeight (c i) m α η / freeMass μ (c i) m α := by
  apply div_le_div_of_nonneg_right _ (H.mass_pos i).le
  refine le_trans (setIntegral_mono_on (H.finite i).integrableOn
    (integrable_const (freeWeight (c i) m α η)) measurableSet_Ici ?_) ?_
  · intro r hr
    apply exp_le_exp.mpr
    rcases (show η ≤ r from hr).eq_or_lt with h|h
    · rw [h]
    exact (strictly_decreasing (c i) H.hm H.ha he h).1.le
  have ht := setIntegral_le_integral (s:=Ici η) (integrable_const (μ:=μ)
    (freeWeight (c i) m α η)) (Eventually.of_forall fun _ => (exp_pos _).le)
  simpa using ht

theorem Common.tail_zero {η : ℝ} (he : 0<η) (y : ℝ) :
    Tendsto (fun i => exp (y*physical b (d i))*upperTail μ (c i) m α η) l (𝓝 0) := by
  have hv := (physical_limit b).comp H.hd
  have hu := pressure_limit b c H.hd H.hc H.hm α he
  refine squeeze_zero' (Eventually.of_forall fun i => mul_nonneg (exp_pos _).le
    (div_nonneg (integral_nonneg fun r => (exp_pos _).le) (H.mass_pos i).le)) ?_
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hv))
  filter_upwards [hv.eventually_gt_atTop 0,hu.eventually_lt_const
    (show bulk m α η<bulk m α η+1 by linarith),H.infinite.eventually_ge_atTop
    (bulk m α η+y+2)] with i hvol hd' hl
  have hv' : 0<physical b (d i) := hvol
  apply (mul_le_mul_of_nonneg_left (H.tail_bound i he) (exp_pos _).le).trans
  change _ ≤ exp (-(physical b (d i)))
  rw [freeWeight,←mul_div_assoc,←exp_add,←exp_log (H.mass_pos i),←exp_sub]
  exact exp_le_exp.mpr (by linarith only [(div_lt_iff₀ hv').mp hd',(le_div_iff₀ hv').mp hl])

end UV.FixedShape
