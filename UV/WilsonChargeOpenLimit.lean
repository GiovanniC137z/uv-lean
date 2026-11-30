import UV.WilsonChargeGalerkin

/-! Removal of the charged Fourier cutoff in the open Wilson line. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter MeasureTheory UV.SectorPlane UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology

abbrev ChargedSpace := ℓ²(FourierSpinSlot,ℂ)

private theorem permuted_norm {I J : Type*} [Fintype I] [Fintype J] (e : J≃I) (v : I→ℂ) :
    ‖(WithLp.toLp 2 (v ∘ e) : EuclideanSpace ℂ J)‖=‖(WithLp.toLp 2 v : EuclideanSpace ℂ I)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact e.sum_comp (fun i => ‖v i‖^2)

theorem norm_reindex_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I I ℂ) (e : J≃I) : ‖M.submatrix e e‖≤‖M‖ := by
  rw [cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖(WithLp.toLp 2 (M.submatrix e e *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ J)‖≤_
  rw [submatrix_mulVec_equiv,permuted_norm]
  let y : EuclideanSpace ℂ I := WithLp.toLp 2 (WithLp.ofLp x ∘ e.symm)
  apply ((toEuclideanCLM (n:=I) (𝕜:=ℂ) M).le_opNorm y).trans_eq
  exact congrArg (‖M‖ * ·) (permuted_norm e.symm _)

def relativeBlock {m w g : ℝ} {h : Fin 4→ℝ} {F : Fin 4→Bool→Torus→ℂ}
    (hs : Summable (fun q : FourierSpinSlot×FourierSpinSlot => ‖chargedKernel m w g h F q.1 q.2‖^2)) :
    ChargedSpace→L[ℂ]ChargedSpace := 1+fullMatrixOperator (chargedKernel m w g h F) hs

def measuredMatrix (s : Finset TorusMode) (m w g : ℝ) (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ) :=
  1+(g:ℂ) • sampleSection (fun k : s => k.val) m w h F

theorem compressed_relative {m w g : ℝ} {h : Fin 4→ℝ} {F : Fin 4→Bool→Torus→ℂ}
    (hs : Summable (fun q : FourierSpinSlot×FourierSpinSlot => ‖chargedKernel m w g h F q.1 q.2‖^2))
    (s : Finset TorusMode) :
    schurSection (modeBasis FourierSpinSlot) (spinBox s) (relativeBlock hs)=
      (measuredMatrix s m w g h F).submatrix (spinBoxEquiv s).symm (spinBoxEquiv s).symm := by
  ext i j
  let b := modeBasis FourierSpinSlot
  change inner ℂ (b i) ((1+fullMatrixOperator _ hs) (b j))=_
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,inner_add_right,
    full_matrix_entry,orthonormal_iff_ite.mp b.orthonormal]
  change (if i.val=j.val then (1:ℂ) else 0)+_=
    (1:Matrix (Fin 4×s) (Fin 4×s) ℂ) ((spinBoxEquiv s).symm i) ((spinBoxEquiv s).symm j)+_
  rw [Matrix.one_apply]
  congr 1
  simp [Subtype.ext_iff]

theorem measured_relative_bound {m w g : ℝ} (hm : 0<m) (hw : 0≤w) (hg : g∈Set.Icc (0:ℝ) 1)
    (h : Fin 4→ℝ) (hh : ∀ j,1≤h j) (F : Fin 4→Bool→Torus→ℂ)
    (hF : ∀ j,Measurable (F j true)) (unit : ∀ j x,‖F j true x‖=1)
    (rev : ∀ j x,F j false x=conj (F j true (x-wilsonAxisDisplacement j (h j))))
    (s : Finset TorusMode) :
    IsUnit (measuredMatrix s m w g h F) ∧ ‖(measuredMatrix s m w g h F)⁻¹‖≤ inverseBound m w := by
  obtain ⟨Y,hy,mom,reverse,lift_eq⟩ := bounded_phase_lift h F hF unit rev
  rw [measuredMatrix,←lift_eq,sample_section_mark _ m w h hy mom 1]
  exact relative_inverse_bound _ Subtype.val_injective hm hw hg h hh hy mom reverse 1

/-- The relative inverse for the full, measured Wilson operator. Every
finite-mode exhaustion gives the same open response on each source. -/
theorem measured_relative_resolvent {m w g : ℝ} (hm : 0<m) (hw : 0≤w) (hg : g∈Set.Icc (0:ℝ) 1)
    (h : Fin 4→ℝ) (hh : ∀ j,1≤h j) (F : Fin 4→Bool→Torus→ℂ)
    (hF : ∀ j,Measurable (F j true)) (unit : ∀ j x,‖F j true x‖=1)
    (rev : ∀ j x,F j false x=conj (F j true (x-wilsonAxisDisplacement j (h j)))) :
    let hs := measured_kernel_square hm hw g h hh F hF unit rev
    let T := relativeBlock hs
    let b := modeBasis FourierSpinSlot
    ∃ R : ChargedSpace→L[ℂ]ChargedSpace, R*T=1 ∧ T*R=1 ∧ ‖R‖≤ inverseBound m w ∧
      ∀ y, Tendsto (fun s => schurWrite b (spinBox s) (toEuclideanCLM (n:=spinBox s) (𝕜:=ℂ)
        (schurSection b (spinBox s) T)⁻¹ (schurRead b (spinBox s) y))) atTop (𝓝 (R y)) := by
  intro hs T b
  have hc : 0≤ inverseBound m w := by unfold inverseBound; positivity
  have ub := measured_relative_bound hm hw hg h hh F hF unit rev
  have un (s) : IsUnit (schurSection b (spinBox s) T) := by
    rw [compressed_relative,isUnit_submatrix_equiv]
    exact (ub s).1
  have bd (s) : ‖(schurSection b (spinBox s) T)⁻¹‖ ≤ inverseBound m w := by
    rw [compressed_relative,inv_submatrix_equiv]
    exact (norm_reindex_le ..).trans (ub s).2
  obtain ⟨R,left,right,norm⟩ := inverse_of_sections b spinBox spin_exhaust T hc un bd
  exact ⟨R,left,right,norm,inverse_sections_tendsto b spinBox spin_exhaust T R right hc un bd⟩

end UV.WilsonCharge
