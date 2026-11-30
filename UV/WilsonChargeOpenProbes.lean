import UV.WilsonChargeOpenMass

/-! Finite collections of fixed charged probes on the compact Wilson
carrier, with a common cutoff on the two Fourier-spin slots. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter MeasureTheory UV.SectorPlane UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

theorem measurable_det {A : Ω→Matrix I I ℂ} (h : ∀ i j,Measurable (fun y => A y i j)) :
    Measurable (fun y => (A y).det) := by
  simp only [det_apply]
  exact Finset.measurable_sum _ fun σ _ => (Finset.measurable_prod _ fun i _ => h (σ i) i).const_smul _

private theorem measurable_inverse_entry {A : Ω→Matrix I I ℂ} (h : ∀ i j,Measurable (fun y => A y i j))
    (i j : I) : Measurable (fun y => (A y)⁻¹ i j) := by
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,adjugate_apply]
  apply (measurable_det h).inv.mul
  apply measurable_det
  intro a b
  by_cases e : a=j
  · subst a; simpa only [updateRow_self] using (measurable_const (a:=(Pi.single i 1 : I→ℂ) b))
  · simpa only [updateRow_ne e] using h a b

def cutOpenPair (s : Finset TorusMode) (m w g : ℝ) (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ)
    (u v : ChargedSpace) :=
  let b := modeBasis FourierSpinSlot
  let e := (spinBoxEquiv s).symm
  let B := (measuredMatrix s m w g h F)⁻¹ * principalWeight s m w
  inner ℂ u (schurWrite b (spinBox s) (toEuclideanCLM (n:=spinBox s) (𝕜:=ℂ)
    (B.submatrix e e) (schurRead b (spinBox s) v)))

theorem cut_pair_measurable (s : Finset TorusMode) (m w g : ℝ) {h : Ω→Fin 4→ℝ}
    (hh : ∀ j,Measurable (fun y => h y j)) {F : Ω→Fin 4→Bool→Torus→ℂ}
    (hF : ∀ j b,Measurable (fun p : Ω×Torus => F p.1 j b p.2)) (u v : ChargedSpace) :
    Measurable (fun y => cutOpenPair s m w g (h y) (F y) u v) := by
  let A y := measuredMatrix s m w g (h y) (F y)
  have ha (i j) : Measurable (fun y => A y i j) :=
    measurable_const.add ((sample_section_measurable _ m w hh hF i j).const_mul _)
  let e := (spinBoxEquiv s).symm
  let b := modeBasis FourierSpinSlot
  let Q := principalWeight s m w
  have hb (i j) : Measurable (fun y => ((A y)⁻¹*Q) i j) :=
    Finset.measurable_sum _ fun k _ => (measurable_inverse_entry ha i k).mul_const _
  simp only [cutOpenPair,schurWrite,inner_sum,inner_smul_right]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul_const
  change Measurable (fun y => ∑ j,((A y)⁻¹*Q) (e i) (e j)*schurRead b (spinBox s) v j)
  exact Finset.measurable_sum _ fun j _ => (hb (e i) (e j)).mul_const _

theorem cut_pair_bound {m w g : ℝ} (hm : 0<m) (hw : 0≤w) (hg : g∈Set.Icc (0:ℝ) 1)
    (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ) (hF : ∀ j,Measurable (F j true))
    (unit : ∀ j x,‖F j true x‖=1) (rev : ∀ j x,F j false x=conj (F j true (x-wilsonAxisDisplacement j (h j))))
    (s : Finset TorusMode) (u v : ChargedSpace) : ‖cutOpenPair s m w g h F u v‖≤‖u‖*(m⁻¹*‖v‖) := by
  let b := modeBasis FourierSpinSlot
  let e := (spinBoxEquiv s).symm
  let B := (measuredMatrix s m w g h F)⁻¹*principalWeight s m w
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [schur_write_norm]
  exact ((toEuclideanCLM (n:=spinBox s) (𝕜:=ℂ) (B.submatrix e e)).le_opNorm _).trans
    (mul_le_mul ((norm_reindex_le B e).trans (measured_open_cutoff_bound hm hw hg h F hF unit rev s))
      (schur_read_le b (spinBox s) v) (norm_nonneg _) (inv_nonneg.mpr hm.le))

def probeBudget (m : ℝ) (u v : I→ChargedSpace) :=
  ∑ σ : Equiv.Perm I, ∏ i, ‖u (σ i)‖*(m⁻¹*‖v i‖)

theorem probe_det_bound {m : ℝ} (u v : I→ChargedSpace) (A : Matrix I I ℂ)
    (bound : ∀ i j, ‖A i j‖≤‖u i‖*(m⁻¹*‖v j‖)) : ‖A.det‖≤probeBudget m u v := by
  rw [det_apply]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro σ _
  rw [show (Equiv.Perm.sign σ) • (∏ i,A (σ i) i) =
    ((Equiv.Perm.sign σ:ℤ):ℂ)*(∏ i,A (σ i) i) by simp [Units.smul_def,zsmul_eq_mul],
    norm_mul,norm_prod]
  have sign : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖=1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with eq|eq <;> rw [eq] <;> norm_num
  rw [sign,one_mul]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => bound _ _)

end UV.WilsonCharge
