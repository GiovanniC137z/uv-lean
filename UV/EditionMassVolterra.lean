import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Differentiating a first-kind Volterra equation as measures. -/
noncomputable section
namespace UV.EditionMass
open Set MeasureTheory Filter Real

def triangle (R : ℝ) := (Icc 0 R ×ˢ Icc 0 R) ∩ {p : ℝ × ℝ | p.2 ≤ p.1}

variable {R : ℝ} {J D : ℝ → ℝ → ℝ}

private theorem volterra (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hc : ContinuousOn (Function.uncurry J) (triangle R))
    (hd : ContinuousOn (Function.uncurry D) (triangle R))
    (h : ∀ x ∈ Icc 0 R, ∀ v ∈ Icc 0 x, J x v - J v v = ∫ y in Icc v x, D y v)
    {x : ℝ} (hx : x ∈ Icc 0 R) :
    IntegrableOn (fun y => ∫ v in Icc 0 y, D y v ∂ν) (Icc 0 x) ∧
    (∫ y in Icc 0 x, ∫ v in Icc 0 y, D y v ∂ν) =
      (∫ v in Icc 0 x, J x v ∂ν) - (∫ v in Icc 0 x, J v v ∂ν) := by
  let S := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hs : IsClosed S := isClosed_le continuous_snd continuous_fst
  let F := S.indicator (Function.uncurry D)
  have hF : Integrable F ((volume.restrict (Icc 0 x)).prod (ν.restrict (Icc 0 x))) := by
    rw [Measure.prod_restrict]
    apply (integrable_indicator_iff hs.measurableSet).mpr
    unfold IntegrableOn
    rw [Measure.restrict_restrict hs.measurableSet]
    refine (hd.mono ?_).integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).inter_left hs)
    intro p hp
    exact ⟨⟨Icc_subset_Icc_right hx.2 hp.2.1,Icc_subset_Icc_right hx.2 hp.2.2⟩,hp.1⟩
  have left (y : ℝ) (hy : y ∈ Icc 0 x) :
      (∫ v in Icc 0 x, F (y,v) ∂ν) = ∫ v in Icc 0 y, D y v ∂ν := by
    have he : (fun v => F (y,v)) = (Iic y).indicator (D y) := by
      funext v; simp [F,S,indicator]
    rw [he,setIntegral_indicator measurableSet_Iic,
      show Icc 0 x ∩ Iic y = Icc 0 y by ext; simp; grind]
  have right (v : ℝ) (hv : v ∈ Icc 0 x) :
      (∫ y in Icc 0 x, F (y,v)) = J x v - J v v := by
    have he : (fun y => F (y,v)) = (Ici v).indicator (fun y => D y v) := by
      funext y; simp [F,S,indicator]
    rw [he,setIntegral_indicator measurableSet_Ici,
      show Icc 0 x ∩ Ici v = Icc v x by ext; simp; grind,h x hx v hv]
  have hi : IntegrableOn (fun v => J x v) (Icc 0 x) ν :=
    (hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hv =>
      ⟨⟨hx,Icc_subset_Icc_right hx.2 hv⟩,hv.2⟩)).integrableOn_compact isCompact_Icc
  have hj : IntegrableOn (fun v => J v v) (Icc 0 x) ν :=
    (hc.comp (continuous_id.prodMk continuous_id).continuousOn (fun _ hv =>
      ⟨⟨Icc_subset_Icc_right hx.2 hv,Icc_subset_Icc_right hx.2 hv⟩,by simp⟩)).integrableOn_compact isCompact_Icc
  constructor
  · exact hF.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy using left y hy)
  · rw [← setIntegral_congr_fun measurableSet_Icc (show EqOn
        (fun y => ∫ v in Icc 0 x, F (y,v) ∂ν)
        (fun y => ∫ v in Icc 0 y, D y v ∂ν) (Icc 0 x) from fun _ hy => left _ hy),
      integral_integral_swap (f:=fun y v => F (y,v)) hF,← integral_sub hi hj]
    exact setIntegral_congr_fun measurableSet_Icc (fun v hv => right v hv)

/-- Equality of the two locally finite measures on all initial closed
intervals, including at zero and at every atom. The finite signed measure
is written μ = νp − νn. -/
theorem volterra_measure (νp νn : Measure ℝ) [IsFiniteMeasure νp] [IsFiniteMeasure νn]
    (hc : ContinuousOn (Function.uncurry J) (triangle R))
    (hd : ContinuousOn (Function.uncurry D) (triangle R))
    (h : ∀ v ∈ Icc 0 R, ∀ y ∈ Ioo v R, HasDerivAt (fun z => J z v) (D y v) y)
    (hz : ∀ x ∈ Icc 0 R, (∫ v in Icc 0 x, J x v ∂νp) = ∫ v in Icc 0 x, J x v ∂νn)
    (x : ℝ) (hx : x ∈ Icc 0 R) :
    (∫ v in Icc 0 x, J v v ∂νp) - (∫ v in Icc 0 x, J v v ∂νn) =
      -(∫ y in Icc 0 x, (∫ v in Icc 0 y, D y v ∂νp) - (∫ v in Icc 0 y, D y v ∂νn)) := by
  have hf (w : ℝ) (hw : w ∈ Icc 0 R) (v : ℝ) (hv : v ∈ Icc 0 w) :
      J w v - J v v = ∫ y in Icc v w, D y v := by
    have hm : MapsTo (fun y => (y,v)) (Icc v w) (triangle R) := fun _ hy =>
      ⟨⟨⟨hv.1.trans hy.1,hy.2.trans hw.2⟩,Icc_subset_Icc_right hw.2 hv⟩,hy.1⟩
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hv.2]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.2
      (hc.comp (continuous_id.prodMk continuous_const).continuousOn hm)
      (fun y hy => h v (Icc_subset_Icc_right hw.2 hv) y ⟨hy.1,hy.2.trans_le hw.2⟩)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hv.2).mpr
        ((hd.comp (continuous_id.prodMk continuous_const).continuousOn hm).integrableOn_compact
          isCompact_Icc))).symm
  obtain ⟨hp,ep⟩ := volterra νp hc hd hf hx
  obtain ⟨hn,en⟩ := volterra νn hc hd hf hx
  rw [integral_sub hp hn,ep,en,hz x hx]
  ring
end UV.EditionMass
