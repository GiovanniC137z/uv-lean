import UV.WilsonChargePhysicalSection
import UV.WilsonChargeDetBound

/-! Operator and square-sum bounds uniform in the charged cutoff and in the
measured phase. The principal inverse is applied on the outgoing momentum. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev Mat (ι : Type*) := Matrix ι ι ℂ
private abbrev vec {J : Type*} (x : J→ℂ) : EuclideanSpace ℂ J := WithLp.toLp 2 x

private theorem spinless_contract (U : Mat ι) (bound : ∀ x : ι→ℂ,
    (∑ i,‖(U *ᵥ x) i‖^2) ≤ ∑ i,‖x i‖^2) :
    ‖(1:DiracMatrix) ⊗ₖ U‖ ≤ 1 := by
  rw [cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_le_sum
  intro s _
  have calcRow (i : ι) : (toEuclideanCLM (𝕜:=ℂ) (n:=Fin 4×ι) ((1:DiracMatrix) ⊗ₖ U) x) (s,i) =
      (U *ᵥ (fun l => x (s,l))) i := by
    change (((1:DiracMatrix) ⊗ₖ U) *ᵥ WithLp.ofLp x) (s,i) = _
    simp [mulVec,dotProduct,Fintype.sum_prod_type,one_apply,ite_mul]
  simpa only [calcRow] using bound (fun i => x (s,i))

private theorem spin_unit (j : Fin 4) : ‖euclideanGamma j ⊗ₖ (1:Mat ι)‖ ≤ 1 := by
  cases isEmpty_or_nonempty ι with
  | inl empty =>
    letI := empty
    rw [Subsingleton.elim (_ ⊗ₖ _) (0:Mat (Fin 4×ι)),norm_zero]; exact zero_le_one
  | inr nonempty =>
    letI := nonempty
    have gg : euclideanGamma j*euclideanGamma j=1 := by
      simpa [osAxis,diracSlash_single] using diracSlash_sq (osAxis j).val
    apply (CStarRing.norm_of_mem_unitary ?_).le
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (euclideanGamma j ⊗ₖ (1:Mat ι))ᴴ * (euclideanGamma j ⊗ₖ (1:Mat ι))=1
    rw [conjTranspose_kronecker,show (euclideanGamma j)ᴴ = _ from euclideanGamma_isHermitian j,
      conjTranspose_one,←mul_kronecker_mul,gg,one_mul,one_kronecker_one]

/-- The complete spinor hop is bounded on the real charge axis uniformly
in the choice and number of retained reciprocal modes. -/
theorem kinetic_opnorm {w : ℝ} (hw : 0≤w) (h : Fin 4→ℝ) (hlen : ∀ j,1≤h j) (U : Fin 4→Mat ι)
    (contract : ∀ j (x : ι→ℂ), (∑ i, ‖((U j).mulVec x) i‖^2) ≤ ∑ i, ‖x i‖^2) :
    ‖kineticBlock w h U‖ ≤ 4*(1+w) := by
  let V := fun j => (1:DiracMatrix) ⊗ₖ U j
  have vnorm (j : Fin 4) : ‖V j‖≤1 := spinless_contract _ (contract j)
  have negBlock (j : Fin 4) : (euclideanGamma j ⊗ₖ (U j-(U j)ᴴ)) =
      (euclideanGamma j ⊗ₖ (1:Mat ι))*(V j-(V j)ᴴ) := by
    simp only [V,conjTranspose_kronecker,conjTranspose_one,mul_sub,←mul_kronecker_mul,mul_one,one_mul]
    ext i k; simp [mul_sub]
  have posBlock (j : Fin 4) : (1:DiracMatrix) ⊗ₖ (U j+(U j)ᴴ) = V j+(V j)ᴴ := by
    simp only [V,conjTranspose_kronecker,conjTranspose_one,kronecker_add]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : Fin 4,(1+w) := by
      apply sum_le_sum
      intro j _
      apply (norm_sub_le ..).trans
      rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (by have := hlen j; positivity : 0≤1/(2*h j)),abs_of_nonneg (by positivity : 0≤w/2),
        negBlock,posBlock]
      have diff := (norm_sub_le (V j) (V j)ᴴ).trans (add_le_add (vnorm j) ((l2_opNorm_conjTranspose _).le.trans (vnorm j)))
      have plus := (norm_add_le (V j) (V j)ᴴ).trans (add_le_add (vnorm j) ((l2_opNorm_conjTranspose _).le.trans (vnorm j)))
      have spin := (norm_mul_le _ _).trans (mul_le_mul (spin_unit (ι:=ι) j) diff (norm_nonneg _) zero_le_one)
      have hpos := zero_lt_one.trans_le (hlen j)
      have scale : 1/(2*h j) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith [hlen j])
      calc _ ≤ (1/2:ℝ)*(1*(1+1))+(w/2)*(1+1) := add_le_add
              (mul_le_mul scale spin (norm_nonneg _) (by norm_num))
              (mul_le_mul_of_nonneg_left plus (by positivity))
           _ = _ := by ring
    _ = _ := by simp; ring

/-- The row sum of squares is controlled by the operator norm at fixed
outgoing mode. -/
theorem row_square_le (T : Mat ι) (i : ι) : (∑ j,‖T i j‖^2) ≤ ‖T‖^2 := by
  have h := Tᴴ.l2_opNorm_mulVec (EuclideanSpace.single i 1)
  rw [l2_opNorm_conjTranspose,EuclideanSpace.norm_single,norm_one,mul_one] at h
  have squares := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq] at squares
  change (∑ j, ‖(Tᴴ *ᵥ Pi.single i 1) j‖^2) ≤ ‖T‖^2 at squares
  simpa only [mulVec_single_one,col_apply,conjTranspose_apply,Complex.star_def,RCLike.norm_conj] using squares

/-- Summation of the squared inverse quartic principal symbol in four
reciprocal dimensions, including the constant charged mode. -/
theorem principal_square_summable (m w : ℝ) :
    Summable (fun k : TorusMode => ((wilsonPrincipal m w k)⁻¹)^2) := by
  have hs := ENNReal.summable_toReal (wilson_charged_square_budget.trans_lt (by finiteness)).ne
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at hs
  convert hs.div_const ((m+4*w)^2) using 1
  funext k
  simp only [wilsonPrincipal,wilsonChargedFactor,_root_.mul_inv_rev,div_eq_mul_inv,mul_pow,inv_pow,one_mul]

def physicalBudget (m w : ℝ) := 4*(4*(1+w))^2 * ∑' k : TorusMode,((wilsonPrincipal m w k)⁻¹)^2

theorem physical_square_budget (mode : ι→TorusMode) (inject : Function.Injective mode) {m w : ℝ}
    (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (hlen : ∀ j,1≤h j)
    {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
    (mom : ∀ j b (n : ℕ),MeasureTheory.MemLp (fun x => |X j b x|^n) 2 normalizedTorusVolume)
    (rev : ∀ j x, X j false x = -X j true (x-wilsonAxisDisplacement j (h j))) (e : ℝ) :
    squareSum (sectionMark mode m w h meas mom 0 e) ≤ physicalBudget m w := by
  let A := sectionMark mode m w h meas mom 0 e
  let U := fun j => linkMatrix mode (meas j true) (wilsonAxisDisplacement j (h j)) e
  let T := kineticBlock w h U
  let C := 4*(1+w)
  let p := wilsonPrincipal m w
  have tn : ‖T‖≤C := kinetic_opnorm hw h hlen U fun j x => link_matrix_contraction mode inject _ _ e x
  have factor := relative_section_factor mode h meas mom rev hm hw 1 e
  change principalSection mode m w*(1+(1:ℂ) • A) = principalSection mode m w+(1:ℂ) • T at factor
  simp only [one_smul,mul_add,mul_one,add_right_inj] at factor
  have ident (i j : Fin 4×ι) : A i j = ((p (mode i.2))⁻¹:ℝ)*T i j := by
    have eq := congrArg (fun M : Mat (Fin 4×ι) => M i j) factor
    change (principalSection mode m w*A) i j=T i j at eq
    rw [principalSection,diagonal_mul] at eq
    have hp : 0<p (mode i.2) := by dsimp [p,wilsonPrincipal]; positivity
    change _ = (↑((p (mode i.2))⁻¹):ℂ)*T i j
    rw [Complex.ofReal_inv,←eq,←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),one_mul]
  have row (i : Fin 4×ι) : (∑ j,‖A i j‖^2) ≤ (p (mode i.2))⁻¹^2*C^2 := by
    simp only [ident,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,←mul_sum]
    exact mul_le_mul_of_nonneg_left ((row_square_le T i).trans (pow_le_pow_left₀ (norm_nonneg _) tn 2)) (sq_nonneg _)
  have ts : (∑ i,(p (mode i))⁻¹^2) ≤ ∑' k : TorusMode,(p k)⁻¹^2 := by
    exact hasSum_le_inj (f:=fun i : ι => (p (mode i))⁻¹^2) (g:=fun k : TorusMode => (p k)⁻¹^2) mode inject
      (fun _ _ => sq_nonneg _) (fun _ => le_rfl) (hasSum_fintype _) (principal_square_summable m w).hasSum
  calc
    squareSum A ≤ ∑ i : Fin 4×ι, (p (mode i.2))⁻¹^2*C^2 := sum_le_sum fun i _ => row i
    _ = (4*C^2)*∑ i,(p (mode i))⁻¹^2 := by rw [Fintype.sum_prod_type]; simp [←sum_mul]; ring
    _ ≤ physicalBudget m w := mul_le_mul_of_nonneg_left ts (by positivity)

end UV.WilsonCharge
