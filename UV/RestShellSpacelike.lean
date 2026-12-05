import UV.RestShellKinematics

/-! At a spacelike transfer the stabilizer contains boosts of rapidity
log 2. These rule out an invariant probability on timelike rest normals
and force any invariant orthogonal displacement to vanish. -/
noncomputable section
namespace UV.RestShell
open MeasureTheory Real UV.SectorPlane
open scoped RealInnerProductSpace

def nullCoordinate (n : UnitVector Spatial) (p : Momentum) := p.1+⟪n.val,p.2⟫

/-- The boost has cosh(log 2)=5/4 and sinh(log 2)=3/4. -/
def boost (n : UnitVector Spatial) (p : Momentum) : Momentum :=
  ((5*p.1+3*⟪n.val,p.2⟫)/4, p.2+((3*p.1+⟪n.val,p.2⟫)/4) • n.val)

private theorem axis_sq (n : UnitVector Spatial) : ⟪n.val,n.val⟫=1 := by
  rw [real_inner_self_eq_norm_sq,n.property,one_pow]

theorem boost_metric (n : UnitVector Spatial) (p q : Momentum) :
    dot (boost n p) (boost n q)=dot p q := by
  simp only [boost,dot,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,axis_sq,real_inner_comm p.2 n.val]; ring

theorem boost_fixed (n : UnitVector Spatial) (q : Spatial) (h : ⟪n.val,q⟫=0) :
    boost n (0,q)=(0,q) := by simp [boost,h]

theorem boost_doubles (n : UnitVector Spatial) (p : Momentum) :
    nullCoordinate n (boost n p)=2*nullCoordinate n p := by
  simp only [nullCoordinate,boost,inner_add_right,real_inner_smul_right,axis_sq]; ring

private theorem future_coordinate {p : Momentum} (hp : 0<p.1) (hs : 0<dot p p)
    (n : UnitVector Spatial) : 0<nullCoordinate n p := by
  rw [dot_self,shellSquare] at hs
  have hsp := (sq_lt_sq₀ (norm_nonneg p.2) hp.le).mp (sub_pos.mp hs)
  have h := abs_real_inner_le_norm n.val p.2
  rw [n.property,one_mul] at h
  unfold nullCoordinate
  linarith [(abs_le.mp h).1]

theorem invariant_null_coordinate (μ : Measure Momentum) [IsFiniteMeasure μ]
    (n : UnitVector Spatial) (inv : MeasurePreserving (boost n) μ μ) :
    ∀ᵐ p ∂μ, nullCoordinate n p=0 := by
  let f := fun p => (1+|nullCoordinate n p|)⁻¹
  have cf : Continuous f := by
    unfold f nullCoordinate
    exact (continuous_const.add (continuous_fst.add (continuous_const.inner continuous_snd)).abs).inv₀
      (fun p => by positivity)
  have hnorm : ∀ p, ‖f p‖≤1 := by
    intro p
    rw [Real.norm_of_nonneg (by dsimp [f]; positivity : 0≤f p)]
    exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg (nullCoordinate n p)])
  have hf : Integrable f μ := (integrable_const (1:ℝ)).mono' cf.aestronglyMeasurable (ae_of_all _ hnorm)
  have comp := inv.integrable_comp_of_integrable hf
  have eq : (∫ p,f (boost n p) ∂μ) = ∫ p,f p ∂μ := by
    calc _ = ∫ p,f p ∂μ.map (boost n) := (integral_map inv.measurable.aemeasurable cf.aestronglyMeasurable).symm
         _ = _ := by rw [inv.map_eq]
  have mono (p : Momentum) : f (boost n p)≤f p := by
    dsimp [f]
    rw [boost_doubles,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    linarith [abs_nonneg (nullCoordinate n p)]
  have zero : ∫ p,f p-f (boost n p) ∂μ=0 := by
    calc _ = (∫ p,f p ∂μ) - ∫ p,f (boost n p) ∂μ := integral_sub hf comp
         _ = 0 := by rw [eq,sub_self]
  have ae := (integral_eq_zero_iff_of_nonneg (fun p => sub_nonneg.mpr (mono p)) (hf.sub comp)).mp zero
  filter_upwards [ae] with p he
  change f p-f (boost n p)=0 at he
  have hh := sub_eq_zero.mp he
  dsimp [f] at hh
  rw [boost_doubles,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),inv_inj] at hh
  exact abs_eq_zero.mp (by linarith)

/-- A probability on future timelike normals cannot be invariant even
under this one boost. -/
theorem no_invariant_timelike_law (μ : Measure Momentum) [IsProbabilityMeasure μ]
    (n : UnitVector Spatial) (future : ∀ᵐ p ∂μ, 0<p.1 ∧ 0<dot p p) :
    ¬MeasurePreserving (boost n) μ μ := by
  intro h
  obtain ⟨p,hp,hz⟩ := (future.and (invariant_null_coordinate μ n h)).exists
  exact (future_coordinate hp.1 hp.2 n).ne' hz

private def spatialAxis (i : Fin 3) : UnitVector Spatial :=
  ⟨EuclideanSpace.single i 1,by simp [EuclideanSpace.norm_single]⟩

private def opposite (n : UnitVector Spatial) : UnitVector Spatial := ⟨-n.val,by simp [n.property]⟩

/-- In coordinates with Q along the third spatial axis, boosts in the
stabilizer force support on that axis. Orthogonality to Q then fixes Y=0. -/
theorem spacelike_displacement (μ : Measure Momentum) [IsFiniteMeasure μ] {q : ℝ} (hq : q≠0)
    (inv : ∀ n : UnitVector Spatial, ⟪n.val,EuclideanSpace.single (2:Fin 3) q⟫=0 →
      MeasurePreserving (boost n) μ μ) :
    ∀ᵐ p ∂μ, p.1=0 ∧ p.2 0=0 ∧ p.2 1=0 ∧
      (dot p (0,EuclideanSpace.single (2:Fin 3) q)=0 → p=0) := by
  have h₀ := invariant_null_coordinate μ (spatialAxis 0) (inv _ (by
    simp [spatialAxis,EuclideanSpace.inner_single_right,EuclideanSpace.single_apply]))
  have h₁ := invariant_null_coordinate μ (spatialAxis 1) (inv _ (by
    simp [spatialAxis,EuclideanSpace.inner_single_right,EuclideanSpace.single_apply]))
  have hneg := invariant_null_coordinate μ (opposite (spatialAxis 0)) (inv _ (by
    simp [opposite,spatialAxis,EuclideanSpace.inner_single_right,EuclideanSpace.single_apply]))
  filter_upwards [h₀,h₁,hneg] with p a b c
  simp [nullCoordinate,spatialAxis,opposite,EuclideanSpace.inner_single_left] at a b c
  have ht : p.1=0 := by linarith
  have hx : p.2 0=0 := by linarith
  have hy : p.2 1=0 := by linarith
  refine ⟨ht,hx,hy,fun h => ?_⟩
  have hz : p.2 2=0 := by
    simpa [dot,EuclideanSpace.inner_single_right,hq] using h
  apply Prod.ext ht
  ext i
  fin_cases i <;> assumption

end UV.RestShell
