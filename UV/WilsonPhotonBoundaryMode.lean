import UV.WilsonPhotonBoundaryRegression

/-! Real boundary Fourier tests on nonzero modes of the sector-plane
torus. Opposite momenta carry conjugate amplitudes. -/
noncomputable section
namespace UV.WilsonCharge
open Real Matrix Finset Filter MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
def modeEnergy (p : TorusMode) := ‖wilsonIntegerMomentum p‖^2

theorem mode_energy_pos {p : TorusMode} (hp : p≠0) : 0<modeEnergy p := by
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro h
  apply hp
  funext j
  have v := congrArg (fun q : OSFourSpace => q j) h
  change (p j:ℝ)=0 at v
  change p j=0
  exact_mod_cast v

theorem mode_energy_neg (p : TorusMode) : modeEnergy (-p)=modeEnergy p := by
  have neg : wilsonIntegerMomentum (-p) = -wilsonIntegerMomentum p := by
    ext j
    change ((-p j:ℤ):ℝ) = -(p j:ℝ)
    push_cast; rfl
  simp [modeEnergy,neg]

def singleBoundary (p : TorusMode) (j : Fin 4) (c : ℂ) : PhotonHilbert :=
  lp.single 2 p (c • visitRootColumn 0 p j)

def boundaryFourierTest (p : TorusMode) (j : Fin 4) (c : ℂ) : PhotonHilbert :=
  singleBoundary p j c+singleBoundary (-p) j (conj c)

theorem real_mode_conjugate (p : TorusMode) (j : Fin 4) (c : ℂ) :
    boundaryFourierTest (-p) j (conj c)=boundaryFourierTest p j c := by
  simp [boundaryFourierTest,add_comm]

private theorem column_scale (L : VisitDepth) (p : TorusMode) (j : Fin 4) :
    visitRootColumn L p j=(√(wilsonVisitFactor L (modeEnergy p)):ℂ) • visitRootColumn 0 p j := by
  have hl : 0<(L:ℝ) := L.2
  have hp : 0≤wilsonVisitFactor L (modeEnergy p) := by
    rw [wilsonVisitFactor,if_neg hl.ne']; exact (exp_pos _).le.trans (wilson_visit_range hl (sq_nonneg _)).1
  ext k
  change ((√(wilsonVisitFactor L (modeEnergy p)/(2*modeEnergy p))*_ : ℝ):ℂ) =
    (√(wilsonVisitFactor L (modeEnergy p)):ℂ)*((√(wilsonVisitFactor 0 (modeEnergy p)/(2*modeEnergy p))*_ : ℝ):ℂ)
  rw [show wilsonVisitFactor 0 (modeEnergy p)=1 by simp [wilsonVisitFactor]]
  rw [Real.sqrt_div hp,Real.sqrt_div zero_le_one,Real.sqrt_one]
  push_cast
  ring

theorem single_boundary_gram (p : TorusMode) (i j : Fin 4) (a b : ℂ) :
    inner ℝ (singleBoundary p i a) (singleBoundary p j b)=
      (conj a*b*((wilsonTransverseEntry (osAxis i) (osAxis j) (wilsonIntegerMomentum p)/(2*modeEnergy p):ℝ):ℂ)).re := by
  rw [singleBoundary,singleBoundary,lp.inner_single_left (𝕜:=ℝ),lp.single_apply_self,real_inner_eq_re_inner ℂ,inner_smul_left,inner_smul_right,
    visit_root_column_gram (by norm_num : (0:ℝ)≤0)]
  simp only [wilsonVisitedMatrix,wilsonVisitFactor,if_true,mul_one,modeEnergy,RCLike.re_eq_complex_re]
  congr 1
  ring

theorem single_boundary_orthogonal (p q : TorusMode) (hpq : p≠q) (i j : Fin 4) (a b : ℂ) :
    inner ℝ (singleBoundary p i a) (singleBoundary q j b)=0 := by
  simp only [singleBoundary,lp.inner_single_left,lp.single_apply_ne 2 _ _ hpq,inner_zero_right]

/-- Each Fourier component of a real boundary quadrature has the full
harmonic boundary-to-visit transfer on its matching interval. -/
theorem boundary_interval_port {p : TorusMode} (hp : p≠0) (i j : Fin 4) (a : ℂ) (L : VisitDepth)
    (h : HopLength) (x : Torus) :
    boundaryRegression L (modeEnergy p)*inner ℝ (singleBoundary p i a) (photonFeature (j,L,h,x))=
      (conj a*segmentCharacter p j h x*
        ((wilsonBoundaryTransfer L (modeEnergy p)*wilsonTransverseEntry (osAxis i) (osAxis j) (wilsonIntegerMomentum p)/
          (2*modeEnergy p):ℝ):ℂ)).re := by
  let z := modeEnergy p
  have mult := (boundary_regression_law L (mode_energy_pos hp)).2.2.2.2.2
  rw [singleBoundary,lp.inner_single_left (𝕜:=ℝ),real_inner_eq_re_inner ℂ]
  change boundaryRegression L z*(inner ℂ (a • visitRootColumn 0 p i) (photonMode (j,L,h,x) p)).re=_
  rw [photonMode,if_neg hp,column_scale,inner_smul_left,inner_smul_right,inner_smul_right,
    visit_root_column_gram (by norm_num : (0:ℝ)≤0)]
  rw [show wilsonVisitedMatrix 0 p i j= ((wilsonTransverseEntry (osAxis i) (osAxis j) (wilsonIntegerMomentum p)/(2*z):ℝ):ℂ) by simp [wilsonVisitedMatrix,wilsonVisitFactor,z,modeEnergy],←Complex.re_ofReal_mul]
  congr 1
  have er := congrArg Complex.ofReal mult
  dsimp only [z,modeEnergy] at er ⊢
  push_cast at er ⊢
  linear_combination conj a*segmentCharacter p j h x*
    ((wilsonTransverseEntry (osAxis i) (osAxis j) (wilsonIntegerMomentum p):ℝ):ℂ)/
      (2*‖wilsonIntegerMomentum p‖^2:ℂ)*er

/-- Distinct mode energies are orthogonal even after pairing the two
Hermitian Fourier components of each real boundary test. -/
theorem different_boundary_energies {p q : TorusMode} (hne : modeEnergy p≠modeEnergy q) (i j : Fin 4) (a b : ℂ) :
    inner ℝ (boundaryFourierTest p i a) (boundaryFourierTest q j b)=0 := by
  have sep {k l : TorusMode} (d : modeEnergy k≠modeEnergy l) : k≠l := fun e => d (congrArg modeEnergy e)
  simp only [boundaryFourierTest,inner_add_left,inner_add_right,single_boundary_orthogonal _ _ (sep hne),
    single_boundary_orthogonal p (-q) (sep (by simpa only [mode_energy_neg] using hne)),
    single_boundary_orthogonal (-p) q (sep (by simpa only [mode_energy_neg] using hne)),
    single_boundary_orthogonal (-p) (-q) (sep (by simpa only [mode_energy_neg] using hne)),add_zero]

/-- The boundary covariance is independent of the positive return.
The projection and its complementary Gaussian variance restore the
ordinary boundary Gram matrix for every pair of nonzero real modes. -/
theorem boundary_gram_at_return (L : VisitDepth) {p q : TorusMode} (hp : p≠0) (i j : Fin 4) (a b : ℂ) :
    (boundaryRegression L (modeEnergy p)*boundaryRegression L (modeEnergy q)+
      boundaryComplement L (modeEnergy p)*boundaryComplement L (modeEnergy q))*
      inner ℝ (boundaryFourierTest p i a) (boundaryFourierTest q j b) =
      inner ℝ (boundaryFourierTest p i a) (boundaryFourierTest q j b) := by
  by_cases eq : modeEnergy q=modeEnergy p
  · rw [eq,←sq,←sq,(boundary_regression_law L (mode_energy_pos hp)).2.2.2.2.1,one_mul]
  · rw [different_boundary_energies (Ne.symm eq),mul_zero]

end UV.WilsonCharge
