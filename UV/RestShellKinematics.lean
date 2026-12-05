import UV.RestShellEntire
import UV.ContinuationVectorialPole
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Rest-space measurements on a fixed sector plane in intrinsic clock and
spatial coordinates. A future massive velocity is Minkowski-unit. The
carrier's pole unit is the separate, fixed unit in the plane embedding. -/
noncomputable section
namespace UV.RestShell
open MeasureTheory Real UV.SectorPlane
open scoped RealInnerProductSpace

abbrev Momentum := ℝ × Spatial

def dot (p q : Momentum) : ℝ := p.1*q.1-⟪p.2,q.2⟫

theorem dot_self (p : Momentum) : dot p p = shellSquare p.1 p.2 := by
  simp only [dot,real_inner_self_eq_norm_sq,shellSquare,pow_two]

theorem dot_comm (p q : Momentum) : dot p q=dot q p := by
  simp only [dot,real_inner_comm p.2 q.2,mul_comm p.1 q.1]

@[simp] theorem dot_add (p q r : Momentum) : dot (p+q) r=dot p r+dot q r := by
  simp [dot,inner_add_left]; ring

@[simp] theorem dot_sub (p q r : Momentum) : dot (p-q) r=dot p r-dot q r := by
  simp [dot,inner_sub_left]; ring

@[simp] theorem dot_smul (c : ℝ) (p q : Momentum) : dot (c • p) q=c*dot p q := by
  simp [dot,real_inner_smul_left]; ring

@[simp] theorem dot_add_right (p q r : Momentum) : dot p (q+r)=dot p q+dot p r := by
  rw [dot_comm p (q+r),dot_add,dot_comm q p,dot_comm r p]

@[simp] theorem dot_sub_right (p q r : Momentum) : dot p (q-r)=dot p q-dot p r := by
  rw [dot_comm p (q-r),dot_sub,dot_comm q p,dot_comm r p]

@[simp] theorem dot_smul_right (c : ℝ) (p q : Momentum) : dot p (c • q)=c*dot p q := by
  rw [dot_comm p (c • q),dot_smul,dot_comm q p]

theorem sector_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (diamond : Plane E) (p : Momentum) :
    ‖(diamond.embedGTL p.1 p.2).1-(diamond.embedGTL 0 0).1‖^2 -
    ‖(diamond.embedGTL p.1 p.2).2-(diamond.embedGTL 0 0).2‖^2 = dot p p := by
  simpa [dot_self,shellSquare] using diamond.pullback_quadratic_form p.1 0 p.2 0

abbrev Velocity := {u : Momentum // 0<u.1 ∧ dot u u=1}

def velocity (p : Momentum) {m : ℝ} (hm : 0<m) (hp : dot p p=m^2) (ht : 0<p.1) :
    Velocity :=
  ⟨m⁻¹ • p, by simpa using mul_pos (inv_pos.mpr hm) ht,
    by rw [dot_smul,dot_comm p,dot_smul,hp]; field_simp⟩

/-- Spatial part of the boost sending the normalized four-velocity to rest. -/
def spatialPart (u : Velocity) (q : Momentum) : Spatial :=
  q.2 + (⟪u.val.2,q.2⟫/(u.val.1+1)-q.1) • u.val.2

theorem spatialPart_norm (u : Velocity) (q : Momentum) :
    ‖spatialPart u q‖^2 = dot q u.val ^2 - dot q q := by
  have hw := u.property.2
  rw [dot,real_inner_self_eq_norm_sq] at hw
  have hnorm : ‖u.val.2‖^2 = u.val.1^2-1 := by linarith [sq u.val.1]
  have den : u.val.1+1 ≠ 0 := by linarith [u.property.1]
  simp only [spatialPart,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right, dot, real_inner_self_eq_norm_sq,real_inner_comm q.2 u.val.2,hnorm]
  field_simp
  ring

/-- One shell draw projected by the adjoint of the chosen orthonormal
spatial triad. Integration takes place before evaluating its radial form. -/
def readout (T : Spatial →ₗᵢ[ℝ] BallSpace) (L : ℝ) (u : Velocity) (q : Momentum) : ℂ :=
  ∫ y : BallSpace, Complex.exp (Complex.I * (L * ⟪spatialPart u q,T.toContinuousLinearMap.adjoint y⟫ : ℝ)) ∂shell

theorem radial (a : BallSpace) (z : ℝ) (h : ‖a‖=|z|) :
    normalShellCharacteristic a=(DiracTransfer.ballMark z : ℂ) := by
  change _=((normalShellCharacteristic (EuclideanSpace.single (0:Fin 248) z)).re : ℂ)
  rw [normal_shell_characteristic_real]
  apply normal_shell_characteristic_radial
  simpa only [EuclideanSpace.norm_single,Real.norm_eq_abs] using h

theorem readout_radial (T : Spatial →ₗᵢ[ℝ] BallSpace) (L : ℝ) (u : Velocity) (q : Momentum) :
    readout T L u q=DiracTransfer.ballMark (L*‖spatialPart u q‖) := by
  calc _ = normalShellCharacteristic (L • T (spatialPart u q)) := by
             unfold readout normalShellCharacteristic
             apply integral_congr_ae
             exact ae_of_all _ fun y => by simp only [real_inner_smul_left,T.toContinuousLinearMap.adjoint_inner_right]; rfl
       _ = _ := radial _ _ (by simp [norm_smul,abs_mul])

/-- Physical real-axis formula. The radicand is nonnegative on the
elastic and pair rays. For complex continuation use the entire squared mark. -/
def chargedFactor (L m τ : ℝ) := DiracTransfer.ballMark (2*L*m*sqrt (τ*(τ-1)))

private theorem mass_shell_contraction (p p' q : Momentum) {m : ℝ}
    (h : dot p p=m^2) (h' : dot p' p'=m^2) (hq : q=p'+p ∨ q=p'-p) :
    (dot q p)^2=(dot q q)^2/4 := by
  rcases hq with rfl | rfl <;>
    simp only [dot_add,dot_sub,dot_add_right,dot_sub_right,h,h',dot_comm p p'] <;> ring

/-- For either routed transfer, the literal charged rest-space expectation
agrees with the one invariant form factor. -/
theorem charged_readout (T : Spatial →ₗᵢ[ℝ] BallSpace) {L m : ℝ} (hm : 0<m)
    (p p' q : Momentum) (hp : dot p p=m^2) (hp' : dot p' p'=m^2) (ht : 0<p.1)
    (hq : q=p'+p ∨ q=p'-p) :
    readout T L (velocity p hm hp ht) q = chargedFactor L m (dot q q/(4*m^2)) := by
  let τ := dot q q/(4*m^2)
  let u := velocity p hm hp ht
  have hv : dot q u.val = m⁻¹*dot q p := by
    change dot q (m⁻¹ • p)=_
    rw [dot_comm,dot_smul,dot_comm p q]
  have proj : ‖spatialPart u q‖^2=(2*m)^2*(τ*(τ-1)) := by
    rw [spatialPart_norm,hv,mul_pow,mass_shell_contraction p p' q hp hp' hq]
    dsimp [τ]; field_simp; ring
  have hrad : 0≤τ*(τ-1) := nonneg_of_mul_nonneg_right
    (proj ▸ sq_nonneg ‖spatialPart u q‖) (by positivity : 0<(2*m)^2)
  have root : ‖spatialPart u q‖=2*m*sqrt (τ*(τ-1)) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hrad, proj]
  rw [readout_radial]
  change (DiracTransfer.ballMark (L*‖spatialPart u q‖) : ℂ) = (chargedFactor L m τ : ℂ)
  rw [root,chargedFactor]
  congr 2; ring

private theorem dot_neg_left (p q : Momentum) : dot (-p) q= -dot p q := by
  change (-p.1) * q.1 - ⟪-p.2,q.2⟫ = -(p.1 * q.1 - ⟪p.2,q.2⟫)
  rw [inner_neg_left]; ring

private theorem dot_neg_self (q : Momentum) : dot (-q) (-q)=dot q q := by
  rw [dot_neg_left,dot_comm q (-q),dot_neg_left,neg_neg]

theorem readout_opposite (T : Spatial →ₗᵢ[ℝ] BallSpace) (L : ℝ) (u : Velocity) (q : Momentum) :
    readout T L u (-q)=readout T L u q := by
  have h : ‖spatialPart u (-q)‖=‖spatialPart u q‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [spatialPart_norm,spatialPart_norm,dot_neg_left,dot_neg_self,neg_sq]
  rw [readout_radial,readout_radial,h]

theorem either_charged_leg (T T' : Spatial →ₗᵢ[ℝ] BallSpace) {m : ℝ} (hm : 0<m) (L : ℝ)
    (p k Q : Momentum) (hp : dot p p=m^2) (hk : dot k k=m^2) (ht : 0<p.1) (ht' : 0<k.1)
    (route : Q=k+p ∨ Q=k-p) :
    readout T L (velocity p hm hp ht) Q=readout T' L (velocity k hm hk ht') Q := by
  rw [charged_readout T hm p k Q hp hk ht route]
  rcases route with plus | minus
  · exact (charged_readout T' hm k p Q hk hp ht' (Or.inl (plus.trans (add_comm k p)))).symm
  · have h := charged_readout T' (L:=L) hm k p (-Q) hk hp ht'
      (Or.inr (by rw [minus,neg_sub]))
    rw [readout_opposite,dot_neg_self] at h
    exact h.symm

theorem charged_normalizations (L m : ℝ) :
    chargedFactor L m 0=1 ∧ chargedFactor L m 1=1 ∧
      ∀ τ, τ≤0 ∨ 1≤τ → |chargedFactor L m τ|≤1 := by
  refine ⟨by simp [chargedFactor,DiracTransfer.ballMark_zero],
    by simp [chargedFactor,DiracTransfer.ballMark_zero],?_⟩
  intro τ _
  exact (Complex.abs_re_le_norm _).trans (normal_shell_characteristic_le_one _)

end UV.RestShell
