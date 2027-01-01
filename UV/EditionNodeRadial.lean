import UV.EditionNodeRecoil

/-! The full solid angle is retained. No isotropy of the observable is needed. -/
noncomputable section
namespace UV.MassNode
open Real Set MeasureTheory UV.SectorPlane
open scoped ENNReal InnerProductSpace

set_option maxHeartbeats 550000 in
theorem polar {m : ℝ} (hm : 0<m) (g : Spatial → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ k, ENNReal.ofReal (1 / √(m^2+‖k‖^2)) * g k) =
      ∫⁻ w : Metric.sphere (0:Spatial) 1,
        (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (m^2*a t)*g ((m*a t) • w.1))
        ∂(volume : Measure Spatial).toSphere := by
  let μ : Measure Spatial := volume
  let e := homeomorphUnitSphereProd Spatial
  let B := fun k : Spatial => ENNReal.ofReal (1 / √(m^2+‖k‖^2)) * g k
  have hb : Measurable B := by unfold B; fun_prop
  let H := fun q : Metric.sphere (0:Spatial) 1 × Ioi (0:ℝ) => B (q.2.1 • q.1.1)
  have hH : Measurable H := by unfold H; fun_prop
  have hp := (μ.measurePreserving_homeomorphUnitSphereProd.symm e.toMeasurableEquiv).lintegral_comp_emb
    e.symm.measurableEmbedding (fun k => B k.1)
  have hd : Module.finrank ℝ Spatial - 1 = 2 := by simp [Spatial]
  rw [hd] at hp
  change (∫⁻ k, B k) = _
  rw [←restrict_compl_singleton (μ:=volume) (0:Spatial),
    ←lintegral_subtype_comap (measurableSet_singleton (0:Spatial)).compl B]
  change (∫⁻ k : ({0}ᶜ : Set Spatial), B k.1 ∂μ.comap Subtype.val) = _
  rw [←hp]
  change (∫⁻ q, H q ∂μ.toSphere.prod (Measure.volumeIoiPow 2)) = _
  rw [lintegral_prod H hH.aemeasurable]
  rw [restrict_compl_singleton]
  apply lintegral_congr
  intro w
  have hs : ‖w.val‖=1 := mem_sphere_zero_iff_norm.mp w.2
  have hq : Measurable (fun r : Ioi (0:ℝ) => H (w,r)) := by fun_prop
  rw [Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hq]
  rw [←change hm (fun r => g (r • w.1)),←lintegral_subtype_comap measurableSet_Ioi
    (fun r => ENNReal.ofReal (r^2/√(m^2+r^2))*g (r • w.1))]
  apply lintegral_congr
  intro r
  have hr : 0<r.val := r.2
  dsimp only [H,B,Pi.mul_apply]
  rw [norm_smul,hs,mul_one,Real.norm_of_nonneg hr.le,←mul_assoc,
    ←ENNReal.ofReal_mul (sq_nonneg _),←mul_div_assoc,mul_one]
end UV.MassNode
