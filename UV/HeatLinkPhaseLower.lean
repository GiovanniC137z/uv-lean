import UV.HeatLinkLiftDiagonal

/-! Lower Hilbert–Schmidt bound for the same full periodized spin
kernel. The diagonal uses the norm-one Wilson phase exactly once. -/

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace UV.HeatLinkMarks

def cellDiagonal (b : NormalReciprocalBasis) (σ : ℝ) (z : OSFourSpace) :=
  ∑' k : NormalReciprocalLattice b, ENNReal.ofReal (liftSize σ ((k:OSFourSpace)+z)^2)

def cellCross (b : NormalReciprocalBasis) (σ : ℝ) (z : OSFourSpace) :=
  ∑' k : NormalReciprocalLattice b, ∑' l : NormalReciprocalLattice b, if l=k then 0 else
    ENNReal.ofReal (liftSize σ ((k:OSFourSpace)+z)*liftSize σ ((l:OSFourSpace)+z))

private theorem cross_meas (b : NormalReciprocalBasis) (σ : ℝ) : Measurable (cellCross b σ) := by
  apply Measurable.ennreal_tsum; intro k
  apply Measurable.ennreal_tsum; intro l
  by_cases h : l=k
  · simp only [h,if_true]; exact measurable_const
  · simp only [if_neg h]
    unfold liftSize density wilsonHeatWindow; fun_prop

theorem diagonal_cell_mass (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ) :
    (∫⁻ z in ZSpan.fundamentalDomain b, cellDiagonal b σ z) = ENNReal.ofReal (liftDiagonal σ) := by
  classical
  have hone (k : NormalReciprocalLattice b) (F : NormalReciprocalLattice b → ℝ≥0∞) :
      (∑' i, if i=k then F i else 0)=F k := by
    rw [tsum_eq_single k (fun i hi => if_neg hi),if_pos rfl]
  have h := period_lift_pairs b hσ ({0} : Set (NormalReciprocalLattice b))
  simp only [indicator,mem_singleton_iff,sub_eq_zero,hone,Submodule.coe_zero,overlap_at_zero hσ] at h
  simpa only [cellDiagonal,pow_two] using h

theorem diagonal_phase_point {b : NormalReciprocalBasis} {σ : ℝ} (hσ : 0<σ)
    (χ : NormalReciprocalLattice b → OSFourSpace → ℂ) (hχ : ∀ k z, ‖χ k z‖=1) (z : OSFourSpace) :
    cellDiagonal b σ z ≤ ‖phasedSpin σ χ z‖ₑ^2+cellCross b σ z := by
  classical
  let v := fun k : NormalReciprocalLattice b => χ k z • spinHS σ ((k:OSFourSpace)+z)
  let g := fun k : NormalReciprocalLattice b => liftSize σ ((k:OSFourSpace)+z)
  have he (i) : ‖v i‖=g i := by rw [show v i=_ from rfl,norm_smul,hχ,one_mul,spinHS_norm hσ]
  have hg (i) : 0≤g i := he i ▸ norm_nonneg _
  have hs : Summable g := lift_sum b hσ z
  have hv : Summable (fun i => ‖v i‖) := by simpa only [he] using hs
  have h := diagonal_le_sum_cross v hv
  simp only [he] at h
  let a := ∑' i, g i
  let off := fun i j => if j=i then 0 else g i*g j
  have hoff (i j) : 0≤off i j := by dsimp [off]; split <;> simp [hg,mul_nonneg]
  have hbound (i j) : off i j≤g i*g j := by dsimp [off]; split <;> simp [hg,mul_nonneg]
  have hr (i) := (hs.mul_left (g i)).of_nonneg_of_le (hoff i) (hbound i)
  have ht : Summable (fun i => ∑' j,off i j) := (hs.mul_right a).of_nonneg_of_le (fun i => tsum_nonneg (hoff i)) (fun i =>
    ((hr i).tsum_le_tsum (hbound i) (hs.mul_left _)).trans_eq tsum_mul_left)
  have hsq : Summable (fun i => g i^2) := (hs.mul_right a).of_nonneg_of_le (fun i => sq_nonneg _) fun i => by
    rw [pow_two]; exact mul_le_mul_of_nonneg_left (hs.le_tsum i (fun j _ => hg j)) (hg i)
  have ho := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hsq,ENNReal.ofReal_add (sq_nonneg _)
    (tsum_nonneg (fun i => tsum_nonneg (hoff i))),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm,
    ENNReal.ofReal_tsum_of_nonneg (fun i => tsum_nonneg (hoff i)) ht] at ho
  apply ho.trans_eq
  congr 1
  apply tsum_congr; intro i
  rw [ENNReal.ofReal_tsum_of_nonneg (hoff i) (hr i)]
  apply tsum_congr; intro j
  by_cases hij : j=i <;> simp [off,g,hij]

theorem wilson_lift_hs_lower (b : NormalReciprocalBasis) :
    ∃ C c : ℝ, 0≤C ∧ 0<c ∧ ∀ σ : ℝ, 0<σ → σ≤1 → ∀ (e : ℝ) (A : OSFourSpace → OSFourSpace) (x : OSFourSpace),
      ENNReal.ofReal (liftDiagonal σ) ≤
      (∫⁻ z in ZSpan.fundamentalDomain b, ‖phasedSpin (b := b) σ
        (fun k z => chordPhase e A x ((k:OSFourSpace)+z)) z‖ₑ^2) +
      ENNReal.ofReal (liftDiagonal σ*C*exp (-c/σ^2)) := by
  obtain ⟨C,c,hC,hc,H⟩ := cell_distinct_overlap b
  refine ⟨C,c,hC,hc,fun σ hσ h₁ e A x => ?_⟩
  rw [←diagonal_cell_mass b hσ]
  have h := lintegral_mono (μ := volume.restrict (ZSpan.fundamentalDomain b))
    (diagonal_phase_point (b := b) hσ (fun k z => chordPhase e A x ((k:OSFourSpace)+z)) (fun _ _ => chordPhase_norm ..))
  rw [lintegral_add_right _ (cross_meas b σ)] at h
  exact h.trans (add_le_add_left (H σ hσ h₁) _)

end UV.HeatLinkMarks
