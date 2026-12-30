import UV.RadialActionRigidity
import UV.ManuscriptReviewNovFreeSlope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Fixing the proper length selects a unique positive first integral. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

def normal (C : ℝ) := 0<C ∧ Tendsto (depth C) atTop (𝓝 1)

theorem speed_pos (h : 0<C) (t : ℝ) : 0 < speed C t := by
  unfold speed
  positivity

theorem length_cont (h : 0<C) : Continuous (fun t => 2 / speed C t) :=
  continuous_const.div (by unfold speed;fun_prop) (fun t => (speed_pos h t).ne')

theorem length_inc (h : 0<C) : StrictMono (depth C) := by
  intro x y hxy
  have hc := length_cont h
  rw [depth,depth,←intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0:ℝ) x) (hc.intervalIntegrable x y)]
  exact lt_add_of_pos_right _ (intervalIntegral.integral_pos hxy hc.continuousOn
    (fun u _ => (div_pos zero_lt_two (speed_pos h u)).le)
    ⟨x,⟨le_rfl,hxy.le⟩,div_pos zero_lt_two (speed_pos h x)⟩)

theorem length_int : IntegrableOn (fun t => 2 / speed 1 t) (Ioi 0) := by
  have hc := length_cont zero_lt_one
  rw [←Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine ((hc.intervalIntegrable 0 1).1).union ?_
  refine ((integrableOn_Ioi_rpow_of_lt (a:=(-3:ℝ)) (by norm_num) zero_lt_one).const_mul
    (2:ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (s:=Ioi (1:ℝ)) measurableSet_Ioi] with u hu
  have hp : 0 < u := zero_lt_one.trans hu
  have hs := speed_pos zero_lt_one u
  have hk : u^3 ≤ speed 1 u := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) hs.le
    rw [←pow_mul,show speed 1 u^2 = 1/3+1*u^6 from Real.sq_sqrt (by positivity)]
    norm_num
  rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0<2/speed 1 u)]
  simp only [Real.rpow_neg hp.le,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left zero_le_two (by positivity) hk

def unitLength := ∫ t in Ioi (0:ℝ),2 / speed 1 t

theorem length_scale (ht : 0<t) (u : ℝ) : depth (t^6) u=t⁻¹*depth 1 (t*u) := by
  unfold depth
  have eq : ∀ x : ℝ,speed (t^6) x=speed 1 (t*x) := by
    intro x
    simp [speed,mul_pow]
  simp_rw [eq]
  rw [intervalIntegral.integral_comp_mul_left (fun x => 2/speed 1 x) ht.ne',mul_zero,smul_eq_mul]

theorem length_limit (ht : 0<t) : Tendsto (depth (t^6)) atTop (𝓝 (t⁻¹*unitLength)) := by
  have h : Tendsto (depth 1) atTop (𝓝 unitLength) :=
    intervalIntegral_tendsto_integral_Ioi 0 length_int tendsto_id
  exact ((h.comp (tendsto_id.const_mul_atTop ht)).const_mul t⁻¹).congr'
    (Eventually.of_forall fun u => (length_scale ht u).symm)

theorem unit_pos : 0 < unitLength := by
  have h : Tendsto (depth 1) atTop (𝓝 unitLength) :=
    intervalIntegral_tendsto_integral_Ioi 0 length_int tendsto_id
  have hk := length_inc zero_lt_one zero_lt_one
  rw [show depth 1 0=0 by simp [depth]] at hk
  exact hk.trans_le (ge_of_tendsto h ((eventually_ge_atTop 1).mono
    (fun _ he => (length_inc zero_lt_one).monotone he)))

theorem normalized : ∃! C,normal C := by
  have h := unit_pos
  refine ⟨unitLength^6,⟨pow_pos h _,by simpa [inv_mul_cancel₀ h.ne'] using length_limit h⟩,?_⟩
  rintro C ⟨hp,H⟩
  let v := C^(1/6:ℝ)
  have hv : 0<v := by unfold v;positivity
  have he : v^6=C := by
    unfold v
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hi := length_limit hv
  rw [he] at hi
  have e := tendsto_nhds_unique hi H
  have e : unitLength=v := by field_simp at e; exact e
  rw [e,he]

end UV.FreeSlope
