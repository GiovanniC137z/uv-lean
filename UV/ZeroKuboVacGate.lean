import UV.ZeroKuboVacEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A vertical leg is an oriented time indicator. Its self-pair is its duration, and its pairing with every projected signal is the actual integral of the scalar potential. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open scoped RealInnerProductSpace
variable (u v : ℝ)

def strip (u v : ℝ) : Signal :=
  indicatorConstLp 2 (measurableSet_Ioc (a:=u) (b:=v)) measure_Ioc_lt_top.ne 1

def gate (u v : ℝ) := if u≤v then strip u v else -strip v u

theorem strip_sq (h : u≤v) : ‖strip u v‖^2=v-u := by
  rw [← real_inner_self_eq_norm_sq,strip,L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    measurableSet_Ioc measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne,
    inter_self,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h)]

theorem gate_sq : ‖gate u v‖^2=|v-u| := by
  unfold gate
  split
  next h => rw [strip_sq u v h,abs_of_nonneg (sub_nonneg.mpr h)]
  next h =>
    rw [norm_neg,strip_sq v u (le_of_not_ge h),abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]

theorem gate_test (x : Signal) : ⟪x,gate u v⟫=∫ s in u..v,x s := by
  rw [real_inner_comm,gate]
  split
  next h =>
    rw [strip,L2.inner_indicatorConstLp_one,intervalIntegral.integral_of_le h]
  next h =>
    rw [inner_neg_left,strip,L2.inner_indicatorConstLp_one,intervalIntegral.integral_of_ge
      (le_of_not_ge h)]

theorem gate_sound (j : Tone) : ⟪clockBasis j,gate u v⟫=∫ s in u..v,sound j s := by
  rw [gate_test]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [sound_ae j] with t ht
  exact fun _ => ht.symm

theorem primitive_move {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s in u..v,f s)=(∫ s in (0:ℝ)..v,f s)-(∫ s in (0:ℝ)..u,f s) := by
  exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)))

theorem primitive_cont {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t => ∫ s in (0:ℝ)..t,f s) :=
  continuous_iff_continuousAt.mpr fun t => (hf.integral_hasStrictDerivAt 0 t).continuousAt

theorem gate_size_up {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hi : Budget volume f M) (h : u≤v) :
    Budget volume (fun t => ∫ s in (t+u)..(t+v),f s) ((v-u)^2*M) := by
  let K : ℝ → ℝ := (Ioc u v).indicator (fun _ => 1)
  have hk : Integrable K :=
    (integrableOn_const (C := (1:ℝ)) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc
  have hn (s) : |K s|=K s := abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
  have he (t : ℝ) : (∫ s in (t+u)..(t+v),f s) = ∫ s,K s*f (t+s) := by
    rw [←intervalIntegral.integral_comp_add_left,intervalIntegral.integral_of_le h]
    rw [←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by by_cases hs : s∈Ioc u v <;> simp [K,hs]
  have hm : Measurable (fun t => ∫ s in (t+u)..(t+v),f s) := by
    simp_rw [fun t => primitive_move (t+u) (t+v) hf]
    exact ((primitive_cont hf).comp (continuous_id.add continuous_const)).measurable.sub
      ((primitive_cont hf).comp (continuous_id.add continuous_const)).measurable
  have hz := young hk (measurable_const.indicator measurableSet_Ioc) hf.measurable hi hm he
  have ha : (∫ s,|K s|)=v-u := by
    simp_rw [hn]
    simp [K,Real.volume_real_Ioc,h]
  rwa [ha] at hz

theorem gate_size {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hi : Budget volume f M) :
    Budget volume (fun t => ∫ s in (t+u)..(t+v),f s) ((v-u)^2*M) := by
  rcases le_total u v with h|h
  · exact gate_size_up u v hf hi h
  have hz := (gate_size_up v u hf hi h).scale (-1)
  rw [neg_one_sq,one_mul,sub_sq_comm u v] at hz
  exact hz.congr (fun t => by rw [neg_one_mul,intervalIntegral.integral_symm,neg_neg])

end UV.SlabPhoton.Vacuum
