import UV.MovingAction

/-! The moving profiles really lie in the original curvature class, including the boundary conditions and local absolute continuity. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable {u χ : ℝ → ℝ} {d : ℝ}


theorem admitted (D : Switch d u χ) (hh : 0<h) (hd : 2*h<d) (hc : 0<c)
    (h2 : ∀ y∈Ioc (0:ℝ) 1, |deriv (deriv (metric u χ h)) y|≤M)
    (hl : ∀ y∈Icc h 1, c*y^2≤metric u χ h y) :
    let f := metric u χ h
    SourceFiniteCurvatureProfile f (deriv f) ∧ action f (deriv f) ≤ budget M c/h := by
  have h0 : u 0=0 := by simpa using (D.base 0 (left_mem_Icc.mpr D.radius.le))
  have h1 : χ 0=0 := by simpa using (D.small 0 (left_mem_Icc.mpr zero_le_one))
  have ha := metric_smooth D h
  have hb := smooth_deriv ha
  have hz : deriv (metric u χ h) 0=0 := by
    have hu := (D.smooth.differentiable (by norm_num) 0).hasDerivAt
    have hw := (D.smoothSwitch.differentiable (by norm_num) (0/h)).hasDerivAt.comp
      0 ((hasDerivAt_id' (0:ℝ)).div_const h)
    change deriv (u * (χ ∘ fun t => t/h)) 0=0
    rw [(hu.mul hw).deriv]
    simp [h0,h1]
  obtain ⟨hi,hh'⟩ := action_le D hh hd hc h2 hl
  exact ⟨⟨ha.continuous.continuousOn,hb.continuous.continuousOn,
    fun x _ => (ha.differentiable (by norm_num) x).hasDerivAt,
    by simp [metric,h0],hz,(same_outer D hh (hd.le.trans D.compact)).trans D.boundary,
    fun x hx => metric_pos D hh ⟨hx.1,hx.2.le⟩,fun a b _ _ _ => smooth_ac hb a b,hi⟩,hh'⟩

end UV.MovingCollar
