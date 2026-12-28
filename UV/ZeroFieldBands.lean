import UV.ContinueNormalHolonomyMagnetic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Horizontal spectral measure per unit four-volume. In a nonzero field there is one Landau sum and one plane of continuous squared momentum. With zero field both planes are continuous. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy
open scoped ENNReal Topology InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000

abbrev planeMeasure : Measure ℝ := volume.restrict (Ioi 0)

structure Band (b : ℝ) where
  μ : Measure ℝ
  scale : ℝ
  positive : 0<scale
  support : ∀ᵐ x ∂μ,0≤x
  finite : ∀ s : ℝ,0<s → Integrable (fun x => exp (-s*x)) μ
  value : ∀ s : ℝ,0<s → scale*(∫ x,exp (-s*x) ∂μ)=scalarMagneticDiagonal b s

theorem plane_laplace {s : ℝ} (hs : 0<s) :
    (∫ x,exp (-s*x) ∂planeMeasure)=s⁻¹ := by
  rw [planeMeasure,integral_exp_mul_Ioi (neg_neg_of_pos hs)]
  simp

theorem plane_support : ∀ᵐ x ∂planeMeasure,0≤x := by
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
  exact le_of_lt hx

def bands {X : Type*} [MeasurableSpace X] {b d : ℝ} (hd : 0<d) (ν : Measure X)
    [SFinite ν] (u : X → ℝ) (hu : Measurable u) (hp : ∀ᵐ x ∂ν,0≤u x)
    (hi : ∀ s : ℝ,0<s → Integrable (fun x => exp (-s*u x)) ν)
    (he : ∀ s : ℝ,0<s → d*((∫ x,exp (-s*u x) ∂ν)*s⁻¹)=scalarMagneticDiagonal b s) :
    Band b := by
  let m := ν.prod planeMeasure
  let w := fun z : X × ℝ => u z.1+z.2
  have hw : Measurable w := (hu.comp measurable_fst).add measurable_snd
  have ep (s : ℝ) : (fun x => exp (-s*x)) ∘ w =
      fun z => exp (-s*u z.1)*exp (-s*z.2) := by
    funext z
    simp only [Function.comp_apply,w,mul_add,Real.exp_add]
  refine ⟨m.map w,d,hd,?_,?_,?_⟩
  · apply (ae_map_iff hw.aemeasurable measurableSet_Ici).mpr
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hw)).mpr
    filter_upwards [hp] with x hx
    filter_upwards [plane_support] with y hy
    exact add_nonneg hx hy
  · intro s hs
    apply (integrable_map_measure (by fun_prop : AEStronglyMeasurable
      (fun x => exp (-s*x)) (m.map w)) hw.aemeasurable).mpr
    rw [ep]
    exact (hi s hs).mul_prod (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0)
  intro s hs
  rw [integral_map hw.aemeasurable (by fun_prop)]
  change d*(∫ z,((fun x => exp (-s*x)) ∘ w) z ∂ν.prod planeMeasure)=_
  rw [ep]
  dsimp only
  rw [integral_prod_mul (fun x => exp (-s*u x)) (fun y => exp (-s*y)),plane_laplace hs]
  exact he s hs

def freeBand : Band 0 :=
  bands (d:=(4*π)⁻¹^2) (by positivity) planeMeasure id measurable_id plane_support
    (fun _ hs => integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0) (by
      intro s hs
      simp only [id,plane_laplace hs,scalarMagneticDiagonal_zero]
      field_simp)

def level (b : ℝ) (j : ℕ) := (2*(j:ℝ)+1)*|b|

theorem level_summable {b s : ℝ} (hb : b≠0) (hs : 0<s) :
    Summable (fun j => exp (-s*level b j)) := by
  have hx : 0 < |b| * s := by positivity
  apply ((summable_geometric_of_lt_one (exp_nonneg _)
    (exp_lt_one_iff.mpr (by linarith : -2*(|b| * s)<0))).mul_left (exp (-(|b| * s)))).congr
  intro j
  dsimp
  rw [←exp_nat_mul,←exp_add]
  congr 1
  unfold level
  ring

def fieldBand {b : ℝ} (hb : b≠0) : Band b := by
  have hi (s : ℝ) (hs : 0<s) :
      Integrable (fun j => exp (-s*level b j)) Measure.count :=
    integrable_count_iff.mpr (level_summable hb hs).norm
  refine bands (d:= |b|/(2*π)/(4*π)) (by positivity) Measure.count (level b)
    (measurable_of_countable _) (.of_forall fun j => by unfold level;positivity) hi ?_
  intro s hs
  have he (j : ℕ) : -s*level b j= -((2*(j:ℝ)+1)*(|b| * s)) := by unfold level;ring
  rw [integral_countable' (hi s hs),scalarMagneticDiagonal_landau hb hs]
  simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul,he]
  ring

def horizontal (b : ℝ) : Band b := by
  by_cases h : b=0
  · subst b
    exact freeBand
  exact fieldBand h

end UV.HorizontalField