import UV.MagneticRateUnique
import UV.MagneticRateFree

/-! Identification of the generator on its full domain. The derivative of
the Duhamel correction at zero uses strong continuity, so no uniform
continuity of the unbounded free generator is assumed. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable {v : ModeSpace} {z : ℝ → ModeSpace} {A : NOp}

def averageKick (A : NOp) (z : ℝ → ModeSpace) (t : ℝ) :=
  ∫ u,convolution A z t (t*u) ∂unitTime

theorem Mild.start (h : Mild A v z) : z 0=v := by
  simpa [heat_zero] using h.value 0 le_rfl

theorem Mild.average_start (h : Mild A v z) : averageKick A z 0=A v := by
  simp [averageKick,unitTime,convolution,h.start,heat_zero,Measure.real,
    Real.volume_Ioo]

theorem Mild.average_cont (h : Mild A v z) :
    ContinuousOn (averageKick A z) (Icc 0 1) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (f:=fun t => ‖A (z t)‖) (A.continuous.comp_continuousOn (h.cont 1)).norm
  have unit {t u : ℝ} (ht : t∈Icc (0:ℝ) 1) (hu : u∈Ioo (0:ℝ) 1) :
      t*u∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ht.1 hu.1.le,(mul_le_of_le_one_right ht.1 hu.2.le).trans ht.2⟩
  refine continuousOn_of_dominated ?_ ?_ (integrable_const B (μ:=unitTime)) ?_
  · intro t ht
    have hc : ContinuousOn (fun u => convolution A z t (t*u)) (Ioo (0:ℝ) 1) :=
      (convolution_cont (A:=A) (h.cont 1) t).comp
        (by fun_prop : ContinuousOn (fun u : ℝ => t*u) (Ioo 0 1)) (fun _ hu => unit ht hu)
    exact hc.aestronglyMeasurable measurableSet_Ioo
  · intro t ht
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))]
      with u hu
    exact (contraction _ _).trans (hB (mem_image_of_mem _ (unit ht hu)))
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))]
    with u hu
  have hc := (h.cont 1).comp (by fun_prop : ContinuousOn (fun t : ℝ => t*u) (Icc 0 1))
    (fun _ ht => unit ht hu)
  have hg : ContinuousOn (fun t => (t-t*u,A (z (t*u)))) (Icc (0:ℝ) 1) :=
    (show ContinuousOn (fun t : ℝ => t-t*u) (Icc 0 1) by fun_prop).prodMk
      (A.continuous.comp_continuousOn hc)
  exact joint_heat.comp_continuousOn hg

theorem Mild.derivative (h : Mild A v z) :
    HasDerivWithinAt (fun t => z t-normalModeHeat t v) (A v) (Ioi 0) 0 := by
  have hl : Tendsto (averageKick A z) (𝓝[>] 0) (𝓝 (A v)) := by
    rw [←h.average_start]
    exact (h.average_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0<t := ht
  have he : t • averageKick A z t=∫ s in (0:ℝ)..t,convolution A z t s := by
    rw [averageKick,unitTime,setIntegral_congr_set Ioo_ae_eq_Ioc,
      ←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.smul_integral_comp_mul_left,
      mul_zero,mul_one]
  rw [slope_def_module,sub_zero,h.start,heat_zero,ContinuousLinearMap.one_apply,
    sub_self,sub_zero,h.value _ hp.le,add_sub_cancel_left,←he,inv_smul_smul₀ hp.ne']

variable (m : Medium) {x : ℝ}

def rate (m : Medium) : NOp := m.M • (1:NOp)-m.W

def fibreGraph (m : Medium) (x : ℝ) (v w : ModeSpace) : Prop :=
  normalGraph v (w - x • rate m v)

theorem fibre_generator (hx : 0≤x) (v w : ModeSpace) :
    HasDerivWithinAt (fun t => fibre m x t v) (-w) (Ioi 0) 0 ↔
      fibreGraph m x v w := by
  have h := (evolved_mild m v hx).derivative
  have hp : HasDerivAt (fun t : ℝ => exp (t*m.M*x)) (m.M*x) 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const m.M).mul_const x).exp using 1
    simp
  have hn : HasDerivAt (fun t : ℝ => exp (-(t*m.M)*x)) (-(m.M*x)) 0 := by
    convert ((((hasDerivAt_id (0:ℝ)).mul_const m.M).neg).mul_const x).exp using 1
    simp
  have hea : kick m x v = x • m.W v := rfl
  have he : rate m v=m.M • v-m.W v := rfl
  unfold fibreGraph
  rw [←mode_derivative]
  constructor
  · intro hf
    have hg : HasDerivWithinAt (evolved m x v) (-w + (m.M*x) • v) (Ioi 0) 0 := by
      have hc := hp.hasDerivWithinAt.fun_smul hf
      simp only [zero_mul,exp_zero,one_smul,fibre_zero,ContinuousLinearMap.one_apply] at hc
      apply hc.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [fibre_evolved m v hx ht,←mul_smul,←exp_add,neg_mul,add_neg_cancel,exp_zero,one_smul]
      simp [evolved_start,fibre_zero]
    have hu := hg.sub h
    rw [hea] at hu
    have hv : -w + (m.M*x) • v-x • m.W v= -(w-x • rate m v) := by
      rw [he,smul_sub,smul_smul,mul_comm x m.M]
      abel
    rw [hv] at hu
    simpa only [Pi.sub_def,sub_sub_cancel] using hu
  intro hf
  have hg := hf.add h
  have hu : -(w-x • rate m v)+kick m x v= -w+(m.M*x) • v := by
    rw [hea,he,smul_sub,smul_smul,mul_comm x m.M]
    abel
  rw [hu] at hg
  have hv : HasDerivWithinAt (evolved m x v) (-w+(m.M*x) • v) (Ioi 0) 0 := by
    simpa only [Pi.add_def,add_sub_cancel] using hg
  have hc := hn.hasDerivWithinAt.fun_smul hv
  simp only [zero_mul,neg_zero,exp_zero,one_smul,evolved_start,neg_smul,
    add_neg_cancel_right] at hc
  apply hc.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact fibre_evolved m v hx ht
  simp [fibre_zero,evolved_start]

end UV.HorizontalField
