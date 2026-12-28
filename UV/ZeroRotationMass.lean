import UV.ZeroRotationHop

/-! The rotation and the signed test factors commute with both continuum integrations. Trace cyclicity eliminates the spin implementer. Each photon contributes the two corresponding frame signs. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

variable {L : Motion} {r : ℕ} {m a : ℝ}

theorem heat_vertex (hm : 0<m) (ha : 0<a) (e : ℝ)
    (u w : Fin r → UnitVector K) (c : Fin r → ℝ)
    (hw : ∀ i,(w i).val = c i • L (u i).val) (p : Q r) :
    heatLogVertex a m e w (L ∘ p) =
      (∏ i,(c i:ℂ)) * heatLogVertex a m e u p := by
  obtain ⟨S⟩ := spin_action L
  let z := ∏ i,(c i:ℂ)
  have he (v : ℝ) : (∫ k,jetDensity m a w (L ∘ p) v k) =
      z • rotate S (∫ k,jetDensity m a u p v k) := by
    rw [←L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
      (jetDensity m a w (L ∘ p) v),←(rotate S).integral_comp_comm,←integral_smul]
    exact integral_congr_ae (ae_of_all _ fun k =>
      heat_jet S u w c hw p (hm.trans_le (le_max_left _ _)) ha _ k)
  have h : loopMatrix a m w (L ∘ p) = z • rotate S (loopMatrix a m u p) := by
    unfold loopMatrix
    simp_rw [he]
    rw [integral_smul,(rotate S).integral_comp_comm]
  change _ * (loopMatrix a m w (L ∘ p)).trace = _ * (_ * (loopMatrix a m u p).trace)
  rw [h,Matrix.trace_smul,rotate_trace,smul_eq_mul]
  simp only [Function.comp_apply,L.norm_map,z]
  ring

theorem bare_rotate {u v U W : UnitVector K} {x y : ℝ}
    (hu : U.val=x • L u.val) (hv : W.val=y • L v.val) (p : K) :
    barePhoton U W (L p) = x*y*barePhoton u v p := by
  simp only [barePhoton,wilsonTransverseEntry,Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton,hu,hv,L.norm_map,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,L.inner_map_map]
  ring

end UV.HeatRotation