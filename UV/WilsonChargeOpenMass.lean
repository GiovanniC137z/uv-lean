import UV.WilsonChargeOpenLimit

/-! The physical inverse, including the principal covariance on its
source slot, on the infinite Fourier-spin space. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter MeasureTheory UV.SectorPlane UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology

private theorem principal_inverse_le {m w : ℝ} (hm : 0<m) (hw : 0≤w) (k : TorusMode) :
    ‖(wilsonPrincipal m w k:ℂ)⁻¹‖ ≤ m⁻¹ := by
  have h : m≤wilsonPrincipal m w k := (by linarith : m≤m+4*w).trans (principal_lower hm hw k)
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hm.trans_le h)]
  exact inv_anti₀ hm h

/-- The principal inverse multiplies each original Fourier-spin slot
by precisely the reciprocal of its own principal symbol. -/
def principalDivision {m w : ℝ} (hm : 0<m) (hw : 0≤w) : ChargedSpace→L[ℂ]ChargedSpace :=
  let f (x : ChargedSpace) (i : FourierSpinSlot) := (wilsonPrincipal m w i.2:ℂ)⁻¹*x i
  have bd (x : ChargedSpace) (i : FourierSpinSlot) : ‖f x i‖^2≤m⁻¹^2*‖x i‖^2 := by
    rw [←mul_pow,norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (principal_inverse_le hm hw _) (norm_nonneg _)) 2
  have hs (x : ChargedSpace) : Summable (fun i => ‖x i‖^2) := by simpa using (lp.memℓp x).summable (by norm_num)
  have mem (x : ChargedSpace) := ((hs x).mul_left (m⁻¹^2)).of_nonneg_of_le (fun i => sq_nonneg ‖f x i‖) (bd x)
  let A : ChargedSpace→ₗ[ℂ]ChargedSpace := {
    toFun := fun x => ⟨f x,memℓp_gen (by simpa using mem x)⟩
    map_add' := fun x y => by ext i; exact mul_add _ _ _
    map_smul' := fun c x => by ext i; exact mul_left_comm _ _ _ }
  A.mkContinuous m⁻¹ fun x => by
    apply lp.norm_le_of_tsum_le (by norm_num) (mul_nonneg (inv_nonneg.mpr hm.le) (norm_nonneg _))
    have b := (mem x).tsum_le_tsum (bd x) ((hs x).mul_left _)
    rw [(hs x).tsum_mul_left, show (∑' i,‖x i‖^2)=‖x‖^2 by simpa using (lp.hasSum_norm (p:=2) (by norm_num) x).tsum_eq,←mul_pow] at b
    simpa using b

def principalWeight (s : Finset TorusMode) (m w : ℝ) : Matrix (Fin 4×s) (Fin 4×s) ℂ :=
  diagonal (fun i => (wilsonPrincipal m w (i.2:TorusMode):ℂ)⁻¹)

private theorem principal_inverse_eq {m w : ℝ} (hm : 0<m) (hw : 0≤w) (s : Finset TorusMode) :
    (principalSection (fun k : s => k.val) m w)⁻¹=principalWeight s m w := by
  apply inv_eq_left_inv
  rw [principalSection,principalWeight,diagonal_mul_diagonal]
  ext1 i j
  by_cases hi : i=j
  · subst j
    have h : 0<wilsonPrincipal m w (i.2:TorusMode) :=
      (by positivity : 0<m+4*w).trans_le (principal_lower hm hw _)
    simp [Complex.ofReal_ne_zero.mpr h.ne']
  · simp [hi]

theorem measured_open_cutoff_bound {m w g : ℝ} (hm : 0<m) (hw : 0≤w) (hg : g∈Set.Icc (0:ℝ) 1)
    (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ)
    (hF : ∀ j,Measurable (F j true)) (unit : ∀ j x,‖F j true x‖=1)
    (rev : ∀ j x,F j false x=conj (F j true (x-wilsonAxisDisplacement j (h j))))
    (s : Finset TorusMode) : ‖(measuredMatrix s m w g h F)⁻¹*principalWeight s m w‖≤m⁻¹ := by
  obtain ⟨Y,hy,mom,reverse,lift_eq⟩ := bounded_phase_lift h F hF unit rev
  let k := fun a : s => a.val
  let U := fun j => linkMatrix k (hy j true) (wilsonAxisDisplacement j (h j)) 1
  let D := fullSection k m w g h U
  have fac : principalSection k m w * measuredMatrix s m w g h F = D := by
    rw [measuredMatrix,←lift_eq,sample_section_mark _ m w h hy mom 1]
    exact relative_section_factor k h hy mom reverse hm hw g 1
  rw [←principal_inverse_eq hm hw,←Matrix.mul_inv_rev,fac,cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm.le)
  have gap := (measured_section_gap k Subtype.val_injective hm hw hg h (fun j => hy j true) 1).2.2.2
  intro x
  exact (gap (WithLp.ofLp x)).trans_eq (by rw [div_eq_inv_mul]; rfl)

private theorem read_division {m w : ℝ} (hm : 0<m) (hw : 0≤w) (s : Finset TorusMode) (x : ChargedSpace) :
    let e := (spinBoxEquiv s).symm
    let b := modeBasis FourierSpinSlot
    schurRead b (spinBox s) (principalDivision hm hw x) = toEuclideanCLM (n:=spinBox s) (𝕜:=ℂ)
      ((principalWeight s m w).submatrix e e) (schurRead b (spinBox s) x) := by
  intro e b
  rw [principalWeight,submatrix_diagonal _ _ e.injective]
  ext i
  change inner ℂ (b i) (principalDivision hm hw x)=
    ((diagonal _ *ᵥ (WithLp.ofLp (schurRead b (spinBox s) x))) i)
  rw [mulVec_diagonal,←b.repr_apply_apply]
  change _ = _ * inner ℂ (b i) x
  rw [←b.repr_apply_apply]
  rfl

/-- The physical open propagator is the Galerkin limit on every
square-summable source. The exact mass bound survives cutoff removal. -/
theorem measured_open_propagator {m w g : ℝ} (hm : 0<m) (hw : 0≤w) (hg : g∈Set.Icc (0:ℝ) 1)
    (h : Fin 4→ℝ) (hh : ∀ j,1≤h j) (F : Fin 4→Bool→Torus→ℂ)
    (hF : ∀ j,Measurable (F j true)) (unit : ∀ j x,‖F j true x‖=1)
    (rev : ∀ j x,F j false x=conj (F j true (x-wilsonAxisDisplacement j (h j)))) :
    let hs := measured_kernel_square hm hw g h hh F hF unit rev
    let b := modeBasis FourierSpinSlot
    let T := relativeBlock hs
    ∃ R : ChargedSpace→L[ℂ]ChargedSpace, R*T=1 ∧ T*R=1 ∧
      ‖R*principalDivision hm hw‖≤m⁻¹ ∧
      ∀ x : ChargedSpace, Tendsto (fun s => schurWrite b (spinBox s)
        (toEuclideanCLM (n:=spinBox s) (𝕜:=ℂ)
         (((measuredMatrix s m w g h F)⁻¹*principalWeight s m w).submatrix (spinBoxEquiv s).symm (spinBoxEquiv s).symm)
         (schurRead b (spinBox s) x))) atTop (𝓝 ((R*principalDivision hm hw) x)) := by
  intro hs b T
  obtain ⟨R,left,right,_,conv⟩ := measured_relative_resolvent hm hw hg h hh F hF unit rev
  let B s := (measuredMatrix s m w g h F)⁻¹*principalWeight s m w
  let Q (s : Finset TorusMode) (x : ChargedSpace) := schurWrite b (spinBox s)
    (toEuclideanCLM (n:=spinBox s) (𝕜:=ℂ)
      ((B s).submatrix (spinBoxEquiv s).symm (spinBoxEquiv s).symm) (schurRead b (spinBox s) x))
  have lim (x : ChargedSpace) : Tendsto (fun s => Q s x) atTop (𝓝 ((R*principalDivision hm hw) x)) := by
    apply (conv (principalDivision hm hw x)).congr
    intro s
    dsimp only [Q,B]
    rw [compressed_relative,inv_submatrix_equiv,read_division,←ContinuousLinearMap.mul_apply,←map_mul,submatrix_mul_equiv]
  refine ⟨R,left,right,ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm.le) (fun x => ?_),lim⟩
  apply le_of_tendsto' (lim x).norm
  intro s
  change ‖Q s x‖≤_
  dsimp only [Q]
  rw [schur_write_norm]
  let e := (spinBoxEquiv s).symm
  have bd : ‖(B s).submatrix e e‖≤m⁻¹ :=
    (norm_reindex_le _ _).trans (measured_open_cutoff_bound hm hw hg h F hF unit rev s)
  exact ((toEuclideanCLM (n:=spinBox s) (𝕜:=ℂ) ((B s).submatrix e e)).le_opNorm _).trans
    (mul_le_mul bd (schur_read_le b _ _) (norm_nonneg _) (inv_nonneg.mpr hm.le))

end UV.WilsonCharge
