import UV.ContinueTwoBandGradedVacuum

/-! Paired modes of an actual finite Hermitian odd hopping operator.
The grading pairs the opposite eigenspaces, and a positive hopping
eigenvector gives two orthonormal onsite directions. -/

noncomputable section
open Matrix Complex Real Filter
open scoped InnerProductSpace Matrix.Norms.L2Operator SchwartzMap Topology

namespace UV.SectorPlane

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "slotOp" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
local notation "Slot" => EuclideanSpace ℂ ι

theorem GradedHopping.beta_twice (A : GradedHopping ι) (x : Slot) :
    slotOp A.beta (slotOp A.beta x)=x := by
  change (slotOp A.beta*slotOp A.beta) x=x
  rw [←map_mul,A.involution,map_one,ContinuousLinearMap.one_apply]

theorem GradedHopping.beta_norm (A : GradedHopping ι) (x : Slot) : ‖slotOp A.beta x‖=‖x‖ := by
  have h := (slotOp A.beta).apply_norm_sq_eq_inner_adjoint_right x
  have hb : (slotOp A.beta).adjoint = slotOp A.beta := by
    change star (slotOp A.beta)=_
    rw [←map_star,star_eq_conjTranspose,A.betaHermitian.eq]
  rw [hb,ContinuousLinearMap.comp_apply,A.beta_twice,inner_self_eq_norm_sq_to_K] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖slotOp A.beta x‖^2=((‖x‖:ℂ)^2).re at h
  simpa only [←Complex.ofReal_pow,Complex.ofReal_re] using h

theorem GradedHopping.reflect_eigen (A : GradedHopping ι) (t : ℂ) (x : Slot) (hx : slotOp A.hop x=t • x) :
    slotOp A.hop (slotOp A.beta x) = (-t) • slotOp A.beta x := by
  have h : A.hop*A.beta = -(A.beta*A.hop) := by rw [A.odd,neg_neg]
  change (slotOp A.hop*slotOp A.beta) x=_
  rw [←map_mul,h,map_neg,map_mul,ContinuousLinearMap.neg_apply]
  change -(slotOp A.beta (slotOp A.hop x))=_
  rw [hx,map_smul,neg_smul]

/-- The involution bijects the full eigenspaces with opposite eigenvalues,
including repeated eigenvalues and the invariant zero eigenspace. -/
def GradedHopping.oppositeEigenspaces (A : GradedHopping ι) (t : ℂ) :
    Module.End.eigenspace (Matrix.toEuclideanLin A.hop) t ≃ₗ[ℂ]
    Module.End.eigenspace (Matrix.toEuclideanLin A.hop) (-t) where
  toFun x := ⟨slotOp A.beta x.val,Module.End.mem_eigenspace_iff.mpr (A.reflect_eigen t _ (Module.End.mem_eigenspace_iff.mp x.property))⟩
  invFun x := ⟨slotOp A.beta x.val,Module.End.mem_eigenspace_iff.mpr (by
    simpa only [neg_neg] using (A.reflect_eigen (-t) _ (Module.End.mem_eigenspace_iff.mp x.property)))⟩
  left_inv x := Subtype.ext (A.beta_twice x.val)
  right_inv x := Subtype.ext (A.beta_twice x.val)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

structure GradedSlotPair (A : GradedHopping ι) (t : ℝ) where
  plus : UnitVector Slot
  minus : UnitVector Slot
  orthogonal : ⟪plus.val,minus.val⟫_ℂ=0
  beta_plus : slotOp A.beta plus.val=plus.val
  beta_minus : slotOp A.beta minus.val= -minus.val
  hop_plus : slotOp A.hop plus.val=(t:ℂ) • minus.val
  hop_minus : slotOp A.hop minus.val=(t:ℂ) • plus.val

/-- The two normalized onsite directions, constructed from any normalized
positive hopping eigenvector and its negative partner. -/
def GradedHopping.slotPair (A : GradedHopping ι) {t : ℝ} (ht : 0<t) (v : UnitVector Slot)
    (hx : slotOp A.hop v.val=(t:ℂ) • v.val) : GradedSlotPair A t := by
  let x := v.val
  let y := slotOp A.beta x
  let r := ((Real.sqrt 2)⁻¹:ℝ)
  have hy : slotOp A.beta y=x := A.beta_twice _
  have hn : ‖y‖=1 := (A.beta_norm _).trans v.property
  have hTy := A.reflect_eigen (t:ℂ) x hx
  change slotOp A.hop y=(-(t:ℂ)) • y at hTy
  have hsym := (isHermitian_iff_isSymmetric.mp A.hopHermitian) x y
  change ⟪slotOp A.hop x,y⟫_ℂ=⟪x,slotOp A.hop y⟫_ℂ at hsym
  rw [hx,hTy,inner_smul_left,inner_smul_right] at hsym
  have hxy : ⟪x,y⟫_ℂ=0 := by
    simp only [conj_ofReal] at hsym
    have hzero : ((2:ℂ)*t)*⟪x,y⟫_ℂ=0 := by linear_combination hsym
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr ht.ne'))
  have hyx : ⟪y,x⟫_ℂ=0 := by rw [←inner_conj_symm,hxy,map_zero]
  have hxnorm : ‖x‖=1 := v.property
  have hr : 0<r := by dsimp [r]; positivity
  have hnorm (z : Slot) (hz : ‖z‖^2=2) : ‖(r:ℂ) • z‖=1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    have hh : ‖z‖=Real.sqrt 2 := by rw [←hz,Real.sqrt_sq (norm_nonneg _)]
    rw [hh,inv_mul_cancel₀ (by positivity)]
  have hplus : ‖x+y‖^2=2 := by rw [norm_add_sq (𝕜 := ℂ),hxy, hxnorm,hn]; norm_num
  have hminus : ‖x-y‖^2=2 := by rw [norm_sub_sq (𝕜 := ℂ),hxy,hxnorm,hn]; norm_num
  refine { plus := ⟨(r:ℂ) • (x+y),hnorm _ hplus⟩,minus := ⟨(r:ℂ) • (x-y),hnorm _ hminus⟩,
           orthogonal := ?_,beta_plus := ?_,beta_minus := ?_,hop_plus := ?_,hop_minus := ?_ }
  · change ⟪(r:ℂ) • (x+y),(r:ℂ) • (x-y)⟫_ℂ=0
    rw [inner_smul_left,inner_smul_right,inner_add_left,inner_sub_right,inner_sub_right,hxy,hyx,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hxnorm,hn]
    simp
  · rw [map_smul,map_add,hy]; change (r:ℂ) • (y+x)=_; rw [add_comm]
  · rw [map_smul,map_sub,hy]; change (r:ℂ) • (y-x)=_; rw [←smul_neg,neg_sub]
  · rw [map_smul,map_add,hx,hTy,neg_smul,←sub_eq_add_neg,←smul_sub,smul_comm]
  · rw [map_smul,map_sub,hx,hTy,neg_smul,sub_neg_eq_add,←smul_add,smul_comm]

/-- The actual positive eigenvalues enumerate the paired directions
with spectral multiplicities. -/
def GradedHopping.spectralSlotPair (A : GradedHopping ι) (i : ι) (ht : 0<A.hopHermitian.eigenvalues i) :
    GradedSlotPair A (A.hopHermitian.eigenvalues i) :=
  A.slotPair ht ⟨A.hopHermitian.eigenvectorBasis i,A.hopHermitian.eigenvectorBasis.norm_eq_one i⟩ (by
    apply WithLp.ofLp_injective
    exact A.hopHermitian.mulVec_eigenvectorBasis i)

variable [Nonempty ι]

theorem graded_lattice_onsite_overlap {L₁ L₂ L₃ m : ℝ} (h₁ : 0<L₁) (h₂ : 0<L₂) (h₃ : 0<L₃)
    (hm : 0<m) (A : Spatial → GradedHopping ι) (f : 𝓢(Spatial,Matrix ι ι ℂ)) (hf : ∀ k,(A k).hop=f k) (s : Spatial) :
    let t := fun p : (ℤ × ℤ × ℤ) × ι => (A (repairTorusMomentum L₁ L₂ L₃ p.1+s)).pairMagnitude p.2
    Summable (fun k => (arctan (t k/m)/2)^2) ∧ Summable (fun k => twoBandGap m (t k)-m) ∧
    ∃ a : ℝ, 0<a ∧ HasProd (fun k => Real.cos (arctan (t k/m)/2)) a ∧
      Tendsto (fun S : Finset ((ℤ × ℤ × ℤ) × ι) => (twoBandCutoffGram m (fun i : S => t i.val)).det) atTop (𝓝 (a:ℂ)) :=
  graded_paired_overlap hm _ (graded_lattice_singular_pairs h₁ h₂ h₃ A f hf s)

end UV.SectorPlane
