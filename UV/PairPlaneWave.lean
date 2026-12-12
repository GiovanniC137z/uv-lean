import UV.PairPlaneHeat

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

open ShellHeat

def inject (d : ℕ) (k : P) := (cut d).symm (k,0)
def axis (d : ℕ) : SectorPlane.UnitVector (Y d) :=
  ⟨EuclideanSpace.single (Sum.inl 0) 1,by simp⟩

theorem inject_inner (k : P) (y : Y d) : ⟪inject d k,y⟫ = ⟪k,proj y⟫ := by
  rw [PiLp.inner_apply,Fintype.sum_sum_type,PiLp.inner_apply]
  have he (i : Fin (d+1)) : inject d k (Sum.inr i) = 0 := rfl
  simp only [he,inner_zero_left,Finset.sum_const_zero,add_zero]
  rfl

theorem inject_norm (d : ℕ) (k : P) : ‖inject d k‖ = ‖k‖ := by
  have h := cut_norm (inject d k)
  simp [proj,inject] at h
  exact h

def ray (d : ℕ) (L v : ℝ) := (L*√v) • (axis d).val
def b (d : ℕ) (L v : ℝ) := ‖normalShellCharacteristic (ray d L v)‖^2

@[fun_prop] theorem b_cont (d : ℕ) (L : ℝ) : Continuous (b d L) :=
  ((normal_shell_characteristic_continuous.comp (show Continuous (ray d L) by
    unfold ray; fun_prop)).norm).pow 2
theorem b_range (d : ℕ) (L v : ℝ) : 0 ≤ b d L v ∧ b d L v ≤ 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (normal_shell_characteristic_le_one _)⟩
theorem b_zero (d : ℕ) (L : ℝ) : b d L 0 = 1 := by
  simp [b,ray,normalShellCharacteristic]

theorem wave_pair (d : ℕ) (L : ℝ) (k : P) :
    (∫ p, wave k (diff L p) ∂pair d) = (b d L (‖k‖^2):ℂ) := by
  let u := L • inject d k
  let f (y : Y d) := Complex.exp (Complex.I*⟪u,y⟫)
  have he (p : Y d × Y d) : wave k (diff L p) = f p.1*conj (f p.2) := by
    unfold wave diff f read u
    rw [inner_sub_right,real_inner_smul_left,real_inner_smul_left,inject_inner,inject_inner,
      real_inner_smul_right,real_inner_smul_right,← Complex.exp_conj]
    rw [Complex.ofReal_sub,mul_sub,sub_eq_add_neg,Complex.exp_add,map_mul,
      Complex.conj_I,Complex.conj_ofReal,neg_mul]
  have hu : ‖u‖ = ‖ray d L (‖k‖^2)‖ := by
    rw [ray,Real.sqrt_sq (norm_nonneg _),norm_smul,norm_smul,(axis d).property,mul_one,norm_mul,
      Real.norm_of_nonneg (norm_nonneg _)]
    rw [inject_norm]
  simp_rw [he]
  rw [integral_prod_mul f (fun y => conj (f y)),integral_conj,Complex.mul_conj,← Complex.sq_norm]
  change (↑(‖normalShellCharacteristic u‖^2):ℂ) = _
  rw [normal_shell_characteristic_radial hu,b]

theorem cosine_pair (d : ℕ) (L : ℝ) (k : P) :
    (∫ p, cos ⟪k,diff L p⟫ ∂pair d) = b d L (‖k‖^2) := by
  have hi : Integrable (fun p => wave k (diff L p)) (pair d) := by
    apply (integrable_const (1:ℝ)).mono' (by unfold wave; fun_prop)
    exact ae_of_all _ (fun p => (wave_norm _ _).le)
  have h := integral_re hi
  rw [wave_pair] at h
  simpa [wave,Complex.exp_re] using h

end UV.PairPlane
