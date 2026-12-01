import UV.RelativeChordSoftGraph

/-! At zero transfer the spin trace of the ordinary relative Wilson
bubble and direct contact equals the differentiated logarithm pointwise. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Real UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

private abbrev P := EuclideanPlaneMomentum
private def planeVertex : P →L[ℝ] DiracMatrix :=
  compressedCliffordVertex.comp heatSectorCoordinates.toContinuousLinearEquiv.toContinuousLinearMap

private theorem kinetic_composed (σ : ℝ) :
    kinetic σ ∘ heatSectorCoordinates = planeVertex ∘ softChord σ := by
  funext p
  simp only [Function.comp_apply,planeVertex,ContinuousLinearMap.comp_apply,softChord,kinetic,map_smul,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,ContinuousLinearEquiv.coe_coe,heatSectorCoordinates.norm_map]

private theorem symbol_derivative (σ : ℝ) (p v : P) :
    fderiv ℝ (kinetic σ ∘ heatSectorCoordinates) p v=planeVertex (softChordDifferential σ p v) := by
  rw [kinetic_composed,(planeVertex.hasFDerivAt.comp p (soft_chord_hasFDerivAt σ p)).fderiv]
  rfl

private theorem symbol_marks (σ : ℝ) (p : P) (u : ConeUnitDirection) :
    mark σ (fun _ : Fin 1 => lockedUnit u) (heatSectorCoordinates p)=planeVertex (softChordDifferential σ p u.val) ∧
    mark σ (fun _ : Fin 2 => lockedUnit u) (heatSectorCoordinates p)=planeVertex (softChordSecond σ p u) := by
  constructor
  · rw [←locked_mark σ (fun _ : Fin 1 => u),iteratedFDeriv_one_apply,symbol_derivative]
  rw [←locked_mark σ (fun _ : Fin 2 => u),iteratedFDeriv_two_apply]
  let D := fderiv ℝ (kinetic σ ∘ heatSectorCoordinates)
  let v := u.val
  let r := fun t : ℝ => p+t • v
  have hr : HasDerivAt r v 0 := by simpa only [r,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have sm : ContDiff ℝ 2 (kinetic σ ∘ heatSectorCoordinates) :=
    ((kinetic_smooth σ).of_le (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).comp heatSectorCoordinates.contDiff
  have ds : ContDiff ℝ 1 D := sm.fderiv_right (by norm_num)
  have h := (((ds.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt 0 hr).clm_apply (hasDerivAt_const (0:ℝ) v))
  have hd : HasDerivAt (fun t => D (r t) v) (fderiv ℝ D p v v) 0 := by
    simpa only [Function.comp_def,r,zero_smul,add_zero,map_zero,zero_add,add_zero] using h
  have hc := planeVertex.hasFDerivAt.comp_hasDerivAt 0 (soft_chord_direction_hasDerivAt_zero 1 σ p u)
  simp only [one_mul,one_smul,Function.comp_def] at hc
  have he t : D (r t) v=planeVertex (softChordDifferential σ (r t) u.val) := symbol_derivative σ _ _
  exact hd.unique (by simpa only [he,r,v] using hc)

private theorem zero_block {m : ℝ} (hm : 0<m) (σ : ℝ) {n : ℕ} (u : ConeUnitDirection)
    (c : ℝ) (a : Fin (n+1) → ℝ) (k : OSFourSpace) :
    (transferVertex u c a 0).blockAtWidths m 0 σ k =
      freeDiracPropagator m k*mark σ (fun _ : Fin (n+1) => lockedUnit u) k := by
  simp [Vertex.blockAtWidths,transferVertex,Vertex.contact,contactAverage,chordShift,relative_chord_free_leg hm]

/-- Retains the sign of the positive log determinant, the spin factor four,
and the Wilson two-mark contact. No angular averaging is used here. -/
theorem relative_chord_polarization_at_zero {m : ℝ} (hm : 0<m) (σ e : ℝ) (u : ConeUnitDirection) (p : P) :
    relativePolarization m σ e u 0 (heatSectorCoordinates p)=deriv (deriv (constantFieldDensity e m σ p u)) 0 := by
  let v := softChordDifferential σ p u.val
  let w := softChordSecond σ p u
  have he z : planeVertex z=Complex.I • diracSlash (heatSectorCoordinates z) := rfl
  obtain ⟨oneMark,twoMark⟩ := symbol_marks σ p u
  simp only [relativePolarization,zero_block hm,oneMark,twoMark,he,heat_native_contact,heat_native_bubble,
    ←Complex.ofReal_sub,Complex.ofReal_re,heatSectorCoordinates.inner_map_map,heatSectorCoordinates.norm_map,
    real_inner_self_eq_norm_sq,(constant_field_density_second e σ hm.ne' p u).deriv]
  change e^2*(_-_) = e^2*(inner ℝ (softLogHessian m p v) v+inner ℝ (softLogGradient m p) w)
  simp only [softLogHessian,softOuter,softLogGradient,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply,inner_sub_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [add_comm (‖p‖^2) (m^2)]
  have hz : m^2+‖p‖^2≠0 := by positivity
  dsimp only [v,w] at *
  field_simp [hz]
  ring

end UV.RelativeSoft
