import UV.WilsonChargeAccretive

/-! Real and strictly positive determinants on all finite physical spinor
sections at every real electric charge and physical visit coefficient. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset UV.FurtherCurvatureShell
open scoped Kronecker ComplexConjugate Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev Mat (ι : Type*) := Matrix ι ι ℂ
private abbrev chirality (ι : Type*) [DecidableEq ι] := normalCoverGamma5 ⊗ₖ (1 : Mat ι)

omit [Fintype ι] in
private theorem principal_tensor (mode : ι→TorusMode) (m w : ℝ) :
    principalSection mode m w = (1:DiracMatrix) ⊗ₖ (diagonal fun i => (wilsonPrincipal m w (mode i):ℂ)) := by
  ext ⟨s,i⟩ ⟨t,k⟩
  by_cases hs : s=t <;> by_cases hi : i=k <;> simp [principalSection,hs,hi]

private theorem flip_tensor (G : DiracMatrix) (V : Mat ι) :
    chirality ι*(G ⊗ₖ V)*chirality ι = (normalCoverGamma5*G*normalCoverGamma5) ⊗ₖ V := by
  simp only [←mul_kronecker_mul,one_mul,mul_one]

private theorem principal_flip (mode : ι→TorusMode) (m w : ℝ) :
    chirality ι*principalSection mode m w*chirality ι = (principalSection mode m w)ᴴ := by
  rw [principal_tensor,flip_tensor,mul_one,normal_chirality_square,conjTranspose_kronecker,conjTranspose_one]
  congr 1
  simp [diagonal_conjTranspose]

private theorem kinetic_flip (w : ℝ) (h : Fin 4→ℝ) (U : Fin 4→Mat ι) :
    chirality ι*kineticBlock w h U*chirality ι = (kineticBlock w h U)ᴴ := by
  have gamma (j : Fin 4) : normalCoverGamma5*euclideanGamma j*normalCoverGamma5 = -euclideanGamma j := by
    have h := normal_chirality_anticommutes (EuclideanSpace.single j 1)
    rw [diracSlash_single] at h
    rw [h,neg_mul,mul_assoc,normal_chirality_square,mul_one]
  rw [kineticBlock,Finset.mul_sum,Finset.sum_mul,conjTranspose_sum]
  apply sum_congr rfl
  intro j _
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,flip_tensor,gamma,mul_one,normal_chirality_square,
    conjTranspose_sub,conjTranspose_smul,conjTranspose_kronecker,conjTranspose_conjTranspose,
    conjTranspose_one,conjTranspose_add,show (euclideanGamma j)ᴴ = _ from euclideanGamma_isHermitian j]
  ext i k
  simp [mul_sub,mul_add]
  ring

theorem section_chirality (mode : ι→TorusMode) (m w g : ℝ) (h : Fin 4→ℝ) (U : Fin 4→Mat ι) :
    chirality ι * fullSection mode m w g h U * chirality ι = (fullSection mode m w g h U)ᴴ := by
  simp only [fullSection,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,principal_flip,kinetic_flip,
    conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal]

private theorem full_det_real (mode : ι→TorusMode) (m w g : ℝ) (h : Fin 4→ℝ) (U : Fin 4→Mat ι) :
    (fullSection mode m w g h U).det.im=0 := by
  have hs : chirality ι*chirality ι=1 := by
    rw [←mul_kronecker_mul,normal_chirality_square,one_mul,one_kronecker_one]
  have hp := congrArg Matrix.det hs
  rw [Matrix.det_mul,Matrix.det_one] at hp
  have eq := congrArg Matrix.det (section_chirality mode m w g h U)
  rw [det_mul,det_mul,mul_right_comm,hp,one_mul,det_conjTranspose] at eq
  have im := congrArg Complex.im eq
  simp only [Complex.star_def,Complex.conj_im] at im
  linarith

/-- Starting at the positive principal determinant and varying the visit
coefficient gives a strictly positive determinant on every finite section.
The gap is uniform over contractions obtained from the physical torus. -/
theorem finite_positive_det (mode : ι→TorusMode) {m w g : ℝ} (hm : 0<m) (hw : 0≤w)
    (hg : g∈Set.Icc (0:ℝ) 1) (h : Fin 4→ℝ) (U : Fin 4→Mat ι)
    (contract : ∀ j (x : ι→ℂ), (∑ i, ‖((U j).mulVec x) i‖^2) ≤ ∑ i, ‖x i‖^2) :
    (fullSection mode m w g h U).det.im=0 ∧ 0 < (fullSection mode m w g h U).det.re := by
  let D := fun t => fullSection mode m w t h U
  have free : 0 < (D 0).det.re := by
    simp only [D,fullSection,Complex.ofReal_zero,zero_smul,add_zero,principalSection,det_diagonal,
      ←Complex.ofReal_prod,Complex.ofReal_re]
    apply prod_pos
    intro i _
    dsimp only [wilsonPrincipal]; positivity
  have cont : Continuous (fun t : ℝ => (D t).det.re) := by
    dsimp [D,fullSection]
    fun_prop
  refine ⟨full_det_real ..,?_⟩
  by_contra! bad
  have hit := intermediate_value_Icc' (f:=fun t : ℝ => (D t).det.re) hg.1 cont.continuousOn
    (show 0 ∈ Set.Icc (D g).det.re (D 0).det.re from ⟨bad,free.le⟩)
  obtain ⟨t,ht,zt⟩ := hit
  have inRange : t∈Set.Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hg.2⟩
  have unit := (inverse_from_gap hm (D t) (full_section_gap mode hm hw inRange h U contract)).1
  have nz := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp unit)
  exact nz (Complex.ext zt (full_det_real ..))

end UV.WilsonCharge
