import Mathlib.MeasureTheory.Function.L2Space
import UV.RevisionGaussExchange
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Absolute cost of a normal edge with two independent photon momenta.
The two clock variables range over a slab of length T. -/
noncomputable section
open Real MeasureTheory Set
namespace UV.Oscillator

theorem time_row {a : ℝ} (ha : 0<a) (t T : ℝ) :
    (∫ s in Icc 0 T, exp (-a*|t-s|)) ≤ 2/a := by
  have h : (∫ s : ℝ, exp (-a*|t-s|)) = 2/a := by
    rw [integral_sub_left_eq_self (fun u => exp (-a*|u|)) volume t,
      integral_comp_abs (f:=fun u => exp (-a*u)),integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0]
    simp [div_eq_mul_inv]
  have hi := Integrable.of_integral_ne_zero (h.trans_ne (by positivity))
  exact (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (fun s => exp_nonneg _)) hi).trans_eq h

def slab (T : ℝ) := volume.restrict (Icc (0:ℝ) T)
instance (T : ℝ) : IsFiniteMeasure (slab T) := by unfold slab; infer_instance

theorem lifetime {a T : ℝ} (ha : 0<a) (ht : 0≤T) :
    Integrable (fun z : ℝ × ℝ => exp (-a*|z.1-z.2|)) ((slab T).prod (slab T)) ∧
    (∫ z : ℝ × ℝ, exp (-a*|z.1-z.2|) ∂(slab T).prod (slab T)) ≤ 2*T/a := by
  have hi : Integrable (fun z : ℝ × ℝ => exp (-a*|z.1-z.2|)) ((slab T).prod (slab T)) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
    filter_upwards with z
    rw [Real.norm_of_nonneg (exp_nonneg _),exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  apply (integral_mono hi.integral_prod_left (integrable_const (2/a))
    (fun t => time_row ha t T)).trans_eq
  rw [integral_const,slab,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal ht,smul_eq_mul]
  ring

def mark (ε : ℝ → ℝ) (f : ℝ → ℂ) (p : ℝ) := ‖f p‖/√(ε p)
def weight (ε : ℝ → ℝ) (f : ℝ → ℂ) := ∫ p, ‖f p‖^2/ε p

theorem normal_edge {ε : ℝ → ℝ} (hp : ∀ p, 0<ε p)
    {f g : ℝ → ℂ} (hf : MemLp (mark ε f) 2 volume) (hg : MemLp (mark ε g) 2 volume) :
    Integrable (fun p => ‖f p * g p‖/ε p) ∧
    (∫ p, ‖f p * g p‖/ε p) ≤ √(weight ε f * weight ε g) := by
  have he : (fun p => ‖f p*g p‖/ε p) = fun p => mark ε f p * mark ε g p := by
    funext p
    rw [norm_mul,mark,mark,div_mul_div_comm,mul_self_sqrt (hp p).le]
  have he' (v : ℝ → ℂ) : (fun p => mark ε v p ^ 2) = fun p => ‖v p‖^2/ε p := by
    funext p;rw [mark,div_pow,sq_sqrt (hp p).le]
  rw [he]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=mark ε f) (g:=mark ε g) (ae_of_all volume fun p => by unfold mark; positivity)
    (ae_of_all volume fun p => by unfold mark;positivity)
    (by simpa using hf) (by simpa using hg)
  have hn : 0≤weight ε f := integral_nonneg fun p => div_nonneg (sq_nonneg _) (hp p).le
  rw [sqrt_mul hn]
  refine ⟨hf.integrable_mul hg,?_⟩
  simpa only [Real.rpow_two,←Real.sqrt_eq_rpow,he',weight] using h


theorem marked {ε : ℝ → ℝ} (hm : Measurable ε) {a : ℝ} (ha : 0<a)
    (he : ∀ p, a ≤ ε p) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (mark ε f) 2 volume := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hb : AEStronglyMeasurable (mark ε f) volume :=
    (hf.norm.aestronglyMeasurable.aemeasurable.div hm.sqrt.aemeasurable).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hb).mpr
  apply (hi.div_const a).mono' (hb.pow 2)
  filter_upwards with p
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),mark,div_pow,sq_sqrt (ha.trans_le (he p)).le]
  exact div_le_div_of_nonneg_left (sq_nonneg _) ha (he p)

theorem sewn {T : ℝ} (ht : 0≤T) {ε : ℝ → ℝ} (hm : Measurable ε)
    {a : ℝ} (ha : 0<a) (he : ∀ p, a ≤ ε p)
    {f g : ℝ → ℂ} (mf : Measurable f) (mg : Measurable g)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    let μ := (volume : Measure ℝ).prod ((slab T).prod (slab T))
    let F := fun z : ℝ × ℝ × ℝ => ‖f z.1*g z.1‖ * exp (-ε z.1*|z.2.1-z.2.2|)
    Integrable F μ ∧
    (∫ z, F z ∂μ) ≤ 2*T*(∫ p, ‖f p*g p‖/ε p) ∧
    2*T*(∫ p, ‖f p*g p‖/ε p) ≤ 2*T*√(weight ε f * weight ε g) := by
  intro μ F
  have hp (p) := ha.trans_le (he p)
  obtain ⟨hi,hc⟩ := normal_edge hp (marked hm ha he hf) (marked hm ha he hg)
  have hu : Integrable F μ := by
    apply ((hf.norm.integrable_mul hg.norm).mul_prod (integrable_const (1:ℝ))).mono'
      (by apply Measurable.aestronglyMeasurable; unfold F; fun_prop)
    filter_upwards with z
    rw [Real.norm_of_nonneg (show 0≤F z by unfold F; positivity)]
    simp only [F,norm_mul,mul_one]
    have := hp z.1
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr this.le) (abs_nonneg _)))
  refine ⟨hu,?_,mul_le_mul_of_nonneg_left hc (by positivity)⟩
  rw [integral_prod _ hu,←integral_const_mul]
  apply integral_mono hu.integral_prod_left (hi.const_mul _)
  intro p
  dsimp only [F]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (lifetime (hp p) ht).2 (norm_nonneg _)).trans_eq (by ring)


end UV.Oscillator
