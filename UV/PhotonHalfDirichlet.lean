import UV.PhotonHalfRegression

/-! Same-side covariance after the full zero-time regression, with vanishing
opposite-side pairing. Orthogonality factorizes the Gaussian characteristic
functional against every test in the closed seam span. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace
namespace UV.PhotonHalf

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ρ : Measure K} {x : ℝ → (K → E) → H} {u v : K → E}

def D (t s : ℝ) (k : K) :=
  (exp (-‖k‖*|t-s|)-exp (-‖k‖*(|t|+|s|)))/(2*‖k‖)

theorem cov (hx : free ρ x) (hu : packet ρ u) (hv : packet ρ v) (t s : ℝ) :
    ⟪fluct ρ x t u,fluct ρ x s v⟫ = ∫ k,D t s k * ⟪u k,v k⟫ ∂ρ := by
  have hh : x 0 (damp s v) ∈ cut ρ x := Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨_,shrink s hv,rfl⟩)
  have ho := (orth hx hu t) _ hh
  rw [fluct,fluct,regression hx hu,regression hx hv,inner_sub_right,real_inner_comm (x 0 _) _,
    ho,sub_zero,inner_sub_left,hx _ _ _ _ hu hv,hx _ _ _ _ (shrink t hu) hv,
    ← integral_sub (abs_raw hu hv t s) (abs_raw (shrink t hu) hv 0 s)]
  apply integral_congr_ae
  filter_upwards with k
  simp only [D,raw,damp,real_inner_smul_left,g,zero_sub,abs_neg,mul_add,exp_add]
  ring

theorem separated (hx : free ρ x) (hu : packet ρ u) (hv : packet ρ v)
    {t s : ℝ} (ht : t ≤ 0) (hs : 0 ≤ s) :
    ⟪fluct ρ x t u,fluct ρ x s v⟫ = 0 := by
  have h : |t-s|=|t|+|s| := by
    rw [abs_of_nonpos (sub_nonpos.mpr (ht.trans hs)),abs_of_nonpos ht,abs_of_nonneg hs]
    ring
  rw [cov hx hu hv]
  simp [D,h]

theorem independence (hx : free ρ x) (hu : packet ρ u) (t : ℝ)
    {y : H} (hy : y ∈ cut ρ x) (a : ℝ) :
    exp (-‖y+a • fluct ρ x t u‖^2/2) =
      exp (-‖y‖^2/2) * exp (-‖a • fluct ρ x t u‖^2/2) := by
  rw [←exp_add,norm_add_sq_real,real_inner_smul_right,fluct,regression hx hu,
    (orth hx hu t) y hy]
  congr 1
  ring

end UV.PhotonHalf
