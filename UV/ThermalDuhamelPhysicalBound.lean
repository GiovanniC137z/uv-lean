import UV.ThermalDuhamelSmoothing

/-! Construction of the insertion graph factor from the physical operator
form inequality on a spectral domain. The inverse square-root energy
map is first used on finite sums and W is only evaluated on its domain. -/
noncomputable section
namespace UV.ThermalPair.Duhamel
open Real Set Submodule
open scoped ComplexInnerProductSpace
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The domain can be the operator domain or just the algebraic span of
the eigenvectors. No boundedness of W in the original Hilbert norm is used. -/
theorem physical_graph_factor (b : HilbertBasis ι ℂ H) (D : Submodule ℂ H)
    (u : ι → D) (hu : ∀ i, (u i:H)=b i) (A W : D →ₗ[ℂ] H) (E : ι → ℝ)
    {a B : ℝ} (ha : 0≤a) (he : ∀ i, 0≤E i+B)
    (eig : ∀ i, A (u i)=(E i:ℂ) • b i)
    (form : ∀ x : D, ‖W x‖^2 ≤ a^2*((⟪(x:H),A x⟫).re+(1+B)*‖x‖^2)) :
    ∃ K : Op H, ‖K‖≤a ∧ ∀ i, K (b i)=((sqrt (1+(E i+B)))⁻¹:ℝ) • W (u i) := by
  classical
  let S := span ℂ (range b)
  let e : Module.Basis ι ℂ S := Module.Basis.span b.orthonormal.linearIndependent
  have eb (i : ι) : (e i:H)=b i := Module.Basis.span_apply _ i
  let w := fun i => (sqrt (1+(E i+B)))⁻¹
  let L := e.constr ℂ (fun i => (w i:ℂ) • u i)
  let G : D →ₗ[ℂ] H := A+((1+B:ℝ):ℂ) • D.subtype
  let I : S →ₗ[ℂ] H := D.subtype.comp L
  let J : S →ₗ[ℂ] H := G.comp L
  have left (i) : I (e i)=(w i:ℂ) • b i := by
    change D.subtype (L (e i))=_
    rw [e.constr_basis, D.subtype.map_smul]
    change _ • (u i:H)=_
    rw [hu]
  have right (i) : J (e i)=(w i:ℂ) • (((1+(E i+B):ℝ):ℂ) • b i) := by
    change G (L (e i))=_
    rw [e.constr_basis,G.map_smul]
    congr 1
    simp only [G,LinearMap.add_apply,LinearMap.smul_apply,eig,D.subtype_apply,hu,←add_smul]
    congr 1
    push_cast
    ring
  have matrix (i j) : ⟪I (e i),J (e j)⟫=⟪(e i:H),(e j:H)⟫ := by
    rw [left,right,eb,eb,inner_smul_left,inner_smul_right,inner_smul_right,
      Complex.conj_ofReal,orthonormal_iff_ite.mp b.orthonormal]
    by_cases ij : i=j
    · subst j
      simp only [if_pos,mul_one]
      have sq := sq_sqrt (show 0≤1+(E i+B) by linarith [he i])
      have nz : sqrt (1+(E i+B))≠0 := (sqrt_pos.mpr (by linarith [he i])).ne'
      norm_cast
      dsimp [w]
      field_simp
      nlinarith
    · simp [ij]
  have row (i) (y : S) : ⟪I (e i),J y⟫=⟪(e i:H),(y:H)⟫ := by
    have maps : (innerₛₗ ℂ (I (e i))).comp J=(innerₛₗ ℂ (e i:H)).comp S.subtype :=
      e.ext (fun j => matrix i j)
    exact DFunLike.congr_fun maps y
  have energy (x y : S) : ⟪I x,J y⟫=⟪(x:H),(y:H)⟫ := by
    have maps : (sesqFormOfInner (𝕜:=ℂ) (J y)).comp I=(sesqFormOfInner (𝕜:=ℂ) (y:H)).comp S.subtype :=
      e.ext (fun i => row i y)
    exact DFunLike.congr_fun maps x
  have bound (x : S) : ‖W (L x)‖≤a*‖x‖ := by
    have val := congrArg Complex.re (energy x x)
    change (⟪(L x:H), A (L x)+((1+B:ℝ):ℂ) • (L x:H)⟫).re=(⟪(x:H),(x:H)⟫).re at val
    have self (z : H) : (⟪z,z⟫).re=‖z‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
    rw [inner_add_right,Complex.add_re,inner_smul_right,Complex.re_ofReal_mul,self,self] at val
    have hh := form (L x)
    change (⟪(L x:H), A (L x)⟫).re+(1+B)*‖L x‖^2=‖x‖^2 at val
    rw [val] at hh
    nlinarith only [hh,mul_nonneg ha (norm_nonneg x)]
  let F : S →L[ℂ] H := (W.comp L).mkContinuous a bound
  have dense : DenseRange S.subtypeL :=
    denseRange_subtype_val.mpr (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
  let K := F.extend S.subtypeL dense isUniformEmbedding_subtype_val.isUniformInducing
  have compat (x : S) : K (x:H)=W (L x) := ContinuousLinearMap.extend_eq _ _ _ _ x
  refine ⟨K,K.opNorm_le_bound ha ?_,?_⟩
  · apply isClosed_property dense (isClosed_le (by fun_prop) (by fun_prop))
    intro x
    change ‖K (x:H)‖≤a*‖x‖
    rw [compat]
    exact bound x
  · intro i
    rw [←eb i,compat,e.constr_basis,W.map_smul]
    exact Complex.coe_smul _ _

/-- The inserted heat operator is constructed on the whole Hilbert space;
its columns agree with W acting after heat evolution on energy eigenvectors. -/
theorem physical_heat_insertion (b : HilbertBasis ι ℂ H) (D : Submodule ℂ H)
    (u : ι → D) (hu : ∀ i, (u i:H)=b i) (A W : D →ₗ[ℂ] H) (E : ι → ℝ)
    {a B t β : ℝ} (ha : 0≤a) (hb : 0≤B) (ht : 0<t) (htb : t≤β)
    (he : ∀ i, 0≤E i+B) (eig : ∀ i, A (u i)=(E i:ℂ) • b i)
    (form : ∀ x : D, ‖W x‖^2 ≤ a^2*((⟪(x:H),A x⟫).re+(1+B)*‖x‖^2)) :
    ∃ T : Op H, (∀ i, T (b i)=(exp (-t*E i):ℝ) • W (u i)) ∧
      ‖T‖≤a*exp (β*B)*(1+(sqrt t)⁻¹) := by
  obtain ⟨K,hK,ev⟩ := physical_graph_factor b D u hu A W E ha he eig form
  obtain ⟨T,heat,norm⟩ := graph_heat_extension b K E ht htb hb he
  refine ⟨T,?_,norm.trans (by gcongr)⟩
  intro i
  rw [heat,ev,smul_smul]
  congr 1
  have nz : sqrt (1+(E i+B)) ≠ 0 := (sqrt_pos.mpr (by linarith [he i])).ne'
  field_simp

end UV.ThermalPair.Duhamel
