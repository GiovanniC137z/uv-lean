import UV.PauliFierzExpansion

/-! Positive spectral tests commute with the actual depth mixture. Fibre prices imply integrability of both sides. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

variable (L:Law)
theorem mixed_test (f:ℝ→ℝ) (m:Measurable f) (a:∀ q,B.M≤q→0≤f q)
    (h:∀ x,Integrable f (B.ρ x e)) (g:Slot→ℝ) (j:∀ x,(∫ q,f q ∂B.ρ x e)=g x)
    (b:∃ C:Slot→ℝ,Paid C ∧ ∀ x,g x≤C x):
    Integrable f (B.mixed e L) ∧ Integrable (fun r=>g (L.slot r)) L.ν ∧
    (∫ q,f q ∂B.mixed e L)=∫ r,g (L.slot r) ∂L.ν:=by
  have p (x:Slot):0≤ᶠ[ae (B.ρ x e)] f:=(B.rho_above x e).mono a
  have k:0≤ᶠ[ae (B.mixed e L)] f:=(B.mixed_above e L).mono a
  have u (x:Slot):0≤g x:=by rw [←j];exact integral_nonneg_of_ae (p _)
  have w (r:Depth):ENNReal.ofReal (g (L.slot r))=∫⁻ z,ENNReal.ofReal (f z) ∂B.ρ (L.slot r) e:=by
    rw [←j];exact ofReal_integral_eq_lintegral_ofReal (h _) (p _)
  have s:Measurable (fun r=>g (L.slot r)):=by
    have l:=((Measure.measurable_lintegral m.ennreal_ofReal).comp (B.slot_prob e L)).ennreal_toReal
    simpa only [Function.comp_def,←w,ENNReal.toReal_ofReal (u _)] using l
  obtain ⟨C,y,r⟩:=b
  have i:Integrable (fun r=>g (L.slot r)) L.ν:=
    (y.integrate L).mono' s.aestronglyMeasurable (.of_forall fun d=>by
      rw [Real.norm_of_nonneg (u _)];exact r _)
  have v:0≤ᶠ[ae L.ν] (fun r=>g (L.slot r)):=.of_forall fun _=>u _
  have d:(∫⁻ z,ENNReal.ofReal (f z) ∂B.mixed e L)=
      ∫⁻ r,ENNReal.ofReal (g (L.slot r)) ∂L.ν:=by
    rw [mixed,Measure.lintegral_bind (B.slot_prob e L).aemeasurable m.ennreal_ofReal.aemeasurable]
    simp_rw [w]
  refine ⟨⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal k).mpr ?_⟩,i,?_⟩
  · rw [d];exact (hasFiniteIntegral_iff_ofReal v).mp i.2
  rw [integral_eq_lintegral_of_nonneg_ae k m.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae v i.1,d]

end Charge

end UV.PauliFierz
