import UV.AxialGreenRows

/-! Absolute integrability for the Gram formula, including the singular neutral endpoint. -/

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

variable (d : ℝ) (f g : RealRadialL2)

theorem ae_pair : ∀ᵐ p ∂radialMeasure.prod μ,p.1∈J ∧ p.2∈J :=
  by
    have hm : ∀ᵐ x ∂μ,x∈J := ae_restrict_mem measurableSet_Ioc
    exact (Measure.quasiMeasurePreserving_fst.ae hm).and (Measure.quasiMeasurePreserving_snd.ae hm)

def form (p : ℝ×ℝ) := K d p.1 p.2*(f p.1*g p.2)

theorem form_int : Integrable (form d f g) (radialMeasure.prod μ) := by
  have h := ((Lp.memLp f).integrable (by norm_num)).norm.mul_prod
    ((Lp.memLp g).integrable (by norm_num)).norm
  have hm : Measurable (fun p : ℝ×ℝ => f p.1*g p.2) := ((Lp.stronglyMeasurable f).measurable.comp measurable_fst).mul
    ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  apply h.mono' ((Gmeas d).mul hm).aestronglyMeasurable
  filter_upwards [ae_pair] with p hp
  change ‖form d f g p‖≤‖f p.1‖*‖g p.2‖
  rw [form,norm_mul,norm_mul,Real.norm_eq_abs (K _ _ _),abs_of_nonneg (K_nn _ hp.1 hp.2)]
  exact mul_le_of_le_one_left (by positivity) (K_le d hp.1 hp.2)

def triple (q : (ℝ×ℝ)×ℝ) :=
  (phi d q.2 q.1.1*phi d q.2 q.1.2)*(f q.1.1*g q.1.2)

theorem triple_meas : Measurable (triple d f g) :=
  ((phi_meas d measurable_snd (measurable_fst.comp measurable_fst)).mul
    (phi_meas d measurable_snd (measurable_snd.comp measurable_fst))).mul
    (((Lp.stronglyMeasurable f).measurable.comp (measurable_fst.comp measurable_fst)).mul
    ((Lp.stronglyMeasurable g).measurable.comp (measurable_snd.comp measurable_fst)))

theorem triple_int : Integrable (triple d f g) ((radialMeasure.prod μ).prod volume) := by
  apply (integrable_prod_iff (triple_meas d f g).aestronglyMeasurable).mpr
  refine ⟨.of_forall fun p => (gram_int d p.1 p.2).mul_const (f p.1*g p.2),?_⟩
  apply (form_int d f g).norm.congr
  filter_upwards [ae_pair] with p hp
  dsimp only [triple,form]
  rw [norm_mul,Real.norm_eq_abs (K d _ _),abs_of_nonneg (K_nn d hp.1 hp.2),←gram d hp.1 hp.2,
    ←integral_mul_const]
  apply integral_congr_ae
  filter_upwards with v
  rw [norm_mul (phi _ _ _ * phi _ _ _),Real.norm_eq_abs (phi _ _ _ * _),abs_of_nonneg (mul_nonneg (phi_nn ..) (phi_nn ..))]

end UV.AxialGreen
