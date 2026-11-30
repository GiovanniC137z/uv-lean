import UV.ThermalPairInteractionFibers

/-! Canonical weak forms for the normalized standing quadratures on the
full photon half-energy domain, allowing infinite occupation support. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open Real UV.SectorPlane MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate

def creationMap {d : ℝ} (hd : 0<d) (j : MaxwellMode) : domain d →ₗ[ℂ] MatterOccupation where
  toFun x := creation hd x.val x.property j
  map_add' x y := by apply lp.ext; funext z; change _*(x.val _+y.val _)=_*_+_*_; ring
  map_smul' a x := by apply lp.ext; funext z; change _*(a*x.val _)=a*(_*_); ring

def annihilationMap {d : ℝ} (hd : 0<d) (j : MaxwellMode) : domain d →ₗ[ℂ] MatterOccupation where
  toFun x := photonAnnihilationRow hd x.val x.property j
  map_add' x y := by apply lp.ext; funext ⟨S,n⟩; change _*(x.val _+y.val _)=_*_+_*_; ring
  map_smul' a x := by apply lp.ext; funext ⟨S,n⟩; change _*(a*x.val _)=a*(_*_); ring

/-- Position `(a†+a)/√(2k)` of the actual nonzero transverse mode. -/
def formPosition {d : ℝ} (hd : 0<d) (j : MaxwellMode) : domain d →ₗ[ℂ] MatterOccupation :=
  ((sqrt (2*photonFrequency d j):ℂ)⁻¹) • (creationMap hd j+annihilationMap hd j)

/-- Momentum `ik(a†−a)/√(2k)` with the same normalizations and domain. -/
def formMomentum {d : ℝ} (hd : 0<d) (j : MaxwellMode) : domain d →ₗ[ℂ] MatterOccupation :=
  (Complex.I*(photonFrequency d j:ℂ)*(sqrt (2*photonFrequency d j):ℂ)⁻¹) •
    (creationMap hd j-annihilationMap hd j)

theorem form_quadratures_symmetric {d : ℝ} (hd : 0<d) (j : MaxwellMode) (x y : domain d) :
    ⟪formPosition hd j x,y.val⟫=⟪x.val,formPosition hd j y⟫ ∧
    ⟪formMomentum hd j x,y.val⟫=⟪x.val,formMomentum hd j y⟫ := by
  have high (u v : domain d) : ⟪creationMap hd j u,v.val⟫=⟪u.val,annihilationMap hd j v⟫ :=
    row_adjoint hd u v u.property v.property j
  have low := congrArg conj (high y x)
  simp only [inner_conj_symm] at low
  simp only [formPosition,formMomentum,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    map_mul,map_inv₀,Complex.conj_I,Complex.conj_ofReal,high x y,←low]
  constructor <;> ring

/-- Diagonal weak CCR from the exact norm difference of the two Fock rows. -/
theorem form_weak_ccr {d : ℝ} (hd : 0<d) (j : MaxwellMode) (x : domain d) :
    ⟪formPosition hd j x,formMomentum hd j x⟫-⟪formMomentum hd j x,formPosition hd j x⟫=
      Complex.I*((‖x.val‖^2:ℝ):ℂ) := by
  let k := photonFrequency d j
  let C := creationMap hd j x
  let A := annihilationMap hd j x
  let t := (sqrt (2*k):ℂ)
  have hk := photonFrequency_pos hd j
  have sq : t*t=2*(k:ℂ) := by
    dsimp only [t]
    exact_mod_cast Real.mul_self_sqrt (show 0≤2*k by dsimp [k]; positivity)
  have hn : t≠0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (show 0<2*k by dsimp [k]; positivity)).ne'
  have cn : ⟪C,C⟫ = ⟪A,A⟫+((‖x.val‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    change (‖C‖:ℂ)^2=(‖A‖:ℂ)^2+((‖x.val‖^2:ℝ):ℂ)
    rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add]
    exact congrArg Complex.ofReal (creation_square hd x.val x.property j)
  change ⟪t⁻¹ • (C+A),(Complex.I*(k:ℂ)*t⁻¹) • (C-A)⟫-
    ⟪(Complex.I*(k:ℂ)*t⁻¹) • (C-A),t⁻¹ • (C+A)⟫=_
  have ht : conj t=t := Complex.conj_ofReal _
  simp only [inner_smul_left,inner_smul_right,inner_add_left,inner_sub_right,inner_sub_left,
    inner_add_right,map_mul,map_inv₀,Complex.conj_I,Complex.conj_ofReal,ht,cn]
  field_simp [hn]
  linear_combination -((‖x.val‖^2:ℝ):ℂ)*sq

/-- A symmetric matter operator acting identically over photon fibers
commutes weakly with the full-domain momentum. No invariance of the
output under another unbounded application is used. -/
theorem form_momentum_current {d : ℝ} (hd : 0<d) (j : MaxwellMode) {T : EndOp}
    (fib : Fiber T) (sym : T.toLinearMap.IsSymmetric) (x y : domain d) :
    ⟪formMomentum hd j x,T y.val⟫=⟪T x.val,formMomentum hd j y⟫ := by
  have high (u v : domain d) : ⟪creationMap hd j u,T v.val⟫=⟪T u.val,annihilationMap hd j v⟫ :=
    (fiber_pairing hd fib u v j).trans (sym u.val _).symm
  have low := congrArg conj (high y x)
  simp only [inner_conj_symm] at low
  simp only [formMomentum,LinearMap.smul_apply,LinearMap.sub_apply,inner_smul_left,inner_smul_right,
    inner_sub_left,inner_sub_right,map_mul,map_inv₀,Complex.conj_I,Complex.conj_ofReal,high x y,←low]
  ring

/-- An explicit bound for each first canonical application in the full
half-energy graph norm. The constant can depend on the selected mode. -/
theorem form_quadratures_bounds {d : ℝ} (hd : 0<d) (j : MaxwellMode) :
    ∃ B : ℝ, 0≤B ∧ ∀ x : domain d,
      ‖formPosition hd j x‖ ≤ B*graphSize d x.val ∧
      ‖formMomentum hd j x‖ ≤ B*graphSize d x.val := by
  let k := photonFrequency d j
  let t := (sqrt (2*k))⁻¹
  let u := (2+sqrt k)/sqrt k
  have hk : 0<k := photonFrequency_pos hd j
  have ht : 0≤t := inv_nonneg.mpr (sqrt_nonneg _)
  have hu : 0≤u := div_nonneg (by positivity) (sqrt_nonneg _)
  refine ⟨(1+k)*t*u,by positivity,?_⟩
  intro x
  let C := creationMap hd j x
  let A := annihilationMap hd j x
  let G := graphSize d x.val
  have hg : 0≤G := sqrt_nonneg _
  have size := row_bound hd x.val x.property j
  have s : ‖C‖+‖A‖≤u*G := by
    change _ ≤ (2+sqrt k)/sqrt k*G
    rw [div_mul_eq_mul_div,le_div_iff₀ (sqrt_pos.mpr hk)]
    have z := add_le_add size.2 size.1
    change sqrt k*‖C‖+sqrt k*‖A‖≤(1+sqrt k)*G+G at z
    linarith only [z]
  have normA : ‖formPosition hd j x‖ = t * ‖C+A‖ := by
    simp only [formPosition,LinearMap.smul_apply,LinearMap.add_apply,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),t,C,A,k]
  have normP : ‖formMomentum hd j x‖ = k*t*‖C-A‖ := by
    simp only [formMomentum,LinearMap.smul_apply,LinearMap.sub_apply,norm_smul,norm_mul,norm_inv,
      Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk.le,
      abs_of_nonneg (sqrt_nonneg _),t,C,A,k]
  rw [normA,normP]
  constructor
  · have bound := mul_le_mul_of_nonneg_left ((norm_add_le C A).trans s) ht
    nlinarith only [bound,mul_nonneg (mul_nonneg (mul_nonneg hk.le ht) hu) hg]
  · have bound := mul_le_mul_of_nonneg_left ((norm_sub_le C A).trans s) (mul_nonneg hk.le ht)
    nlinarith only [bound,mul_nonneg (mul_nonneg ht hu) hg]


/-- The actual projected current of a real spatial standing-mode test is
self-adjoint. The Fourier polarization and spatial readout remain in the
Bochner integral used to define the interaction. -/
theorem real_projection_selfAdjoint {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsFiniteMeasure μ] (d V κ r : ℝ)
    (p : X → ChargeSpatialMomentum) (u : X → UnitVector ChargeSpatialMomentum) (v : MeasureTheory.Lp ℂ 2 μ)
    (real : ∀ᵐ x ∂μ, conj (v x)=v x) :
    IsSelfAdjoint (projection d V κ r p u v) := by
  let F := fun x => conj (v x) • current d V κ r (p x) (u x)
  change star (∫ x,F x ∂μ) = ∫ x,F x ∂μ
  by_cases hi : MeasureTheory.Integrable F μ
  · let A : EndOp →L⋆[ℂ] EndOp := ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    change A (∫ x,F x ∂μ) = ∫ x,F x ∂μ
    rw [←ContinuousLinearMap.integral_comp_commSL (L:=A) (by intro r c; simp) hi]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [real] with x hx
    change star (conj (v x) • (_+star _))=conj (v x) • (_+star _)
    simp only [star_smul,star_add,star_star,Complex.star_def,hx]
    rw [add_comm]
  · rw [MeasureTheory.integral_undef hi,star_zero]

end UV.ThermalPair.Smeared.Interaction
