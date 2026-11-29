import UV.HeatLinkPeriodizedLift

/-! On one locked Euclidean plane, square-integrating all winding
lifts of the spin kernel allows arbitrary real straight Wilson phases. -/

noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped ENNReal RealInnerProductSpace
namespace UV.HeatLinkMarks

abbrev SpinHS := EuclideanSpace ℂ (Fin 4 × Fin 4)

def spinHS (σ : ℝ) (z : OSFourSpace) : SpinHS := WithLp.toLp 2 (fun ij => spinKernel σ z ij.1 ij.2)

theorem spinHS_norm {σ : ℝ} (hσ : 0<σ) (z : OSFourSpace) : ‖spinHS σ z‖=liftSize σ z := by
  have h : ‖spinHS σ z‖^2=liftSize σ z^2 := by
    rw [←spin_hs_square,EuclideanSpace.norm_sq_eq,chargeInclusiveSquare,Fintype.sum_prod_type]
    simp only [Complex.sq_norm]
    rfl
  have hp : 0≤liftSize σ z := div_nonneg (mul_nonneg (norm_nonneg _) (density_pos hσ _).le) (sq_nonneg _)
  nlinarith [norm_nonneg (spinHS σ z)]

def liftEnvelope (b : NormalReciprocalBasis) (σ : ℝ) (z : OSFourSpace) :=
  ∑' k : NormalReciprocalLattice b, ENNReal.ofReal (liftSize σ ((k:OSFourSpace)+z))

theorem full_lift_envelope (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ) :
    (∫⁻ z in ZSpan.fundamentalDomain b, (liftEnvelope b σ z)^2) =
    ∑' w : NormalReciprocalLattice b, ENNReal.ofReal (pairOverlap σ w) := by
  have hp (y : OSFourSpace) : 0≤liftSize σ y := div_nonneg (mul_nonneg (norm_nonneg _) (density_pos hσ _).le) (sq_nonneg _)
  have h := period_lift_pairs b hσ (univ : Set (NormalReciprocalLattice b))
  simp only [indicator_univ] at h
  apply Eq.trans _ h
  apply lintegral_congr; intro z
  rw [pow_two,liftEnvelope,←ENNReal.tsum_mul_right]
  apply tsum_congr; intro k
  rw [←ENNReal.tsum_mul_left]
  exact tsum_congr fun l => (ENNReal.ofReal_mul (hp _)).symm

theorem full_lift_upper (b : NormalReciprocalBasis) :
    ∃ C c : ℝ, 0≤C ∧ 0<c ∧ ∀ σ : ℝ, 0<σ → σ≤1 →
    (∫⁻ z in ZSpan.fundamentalDomain b, (liftEnvelope b σ z)^2) ≤
      ENNReal.ofReal (liftDiagonal σ*(1+C*exp (-c/σ^2))) := by
  classical
  obtain ⟨C,c,hC,hc,H⟩ := total_distinct_lifts b
  refine ⟨C,c,hC,hc,fun σ hσ h₁ => ?_⟩
  obtain ⟨hs,hb⟩ := H σ hσ h₁
  have hpos : 0≤liftDiagonal σ := by unfold liftDiagonal; positivity
  have hne (w : NormalReciprocalLattice b) : 0≤(if w=0 then 0 else pairOverlap σ w) := by split <;> simp [pairOverlap_nonneg hσ]
  rw [full_lift_envelope b hσ, ENNReal.tsum_eq_add_tsum_ite (0 : NormalReciprocalLattice b)]
  simp only [Submodule.coe_zero,overlap_at_zero hσ]
  have h1 : (∑' w : NormalReciprocalLattice b, if w=0 then (0:ℝ≥0∞) else ENNReal.ofReal (pairOverlap σ w)) =
      ENNReal.ofReal (∑' w : NormalReciprocalLattice b, if w=0 then 0 else pairOverlap σ w) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hne hs]
    apply tsum_congr; intro w; split <;> simp_all only [ENNReal.ofReal_zero]
  rw [h1,←ENNReal.ofReal_add hpos (tsum_nonneg hne)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hb]

def phasedSpin {b : NormalReciprocalBasis} (σ : ℝ)
    (χ : NormalReciprocalLattice b → OSFourSpace → ℂ) (z : OSFourSpace) : SpinHS :=
  ∑' k, χ k z • spinHS σ ((k:OSFourSpace)+z)

theorem phased_spin_le {b : NormalReciprocalBasis} {σ : ℝ} (hσ : 0<σ)
    (χ : NormalReciprocalLattice b → OSFourSpace → ℂ) (hχ : ∀ k z, ‖χ k z‖=1) (z : OSFourSpace) :
    ‖phasedSpin σ χ z‖ₑ ≤ liftEnvelope b σ z := by
  apply enorm_tsum_le_tsum_enorm.trans_eq
  apply tsum_congr; intro k
  rw [←ofReal_norm_eq_enorm,norm_smul,hχ,one_mul,spinHS_norm hσ]

def chordPhase (e : ℝ) (A : OSFourSpace → OSFourSpace) (x v : OSFourSpace) : ℂ :=
  Complex.exp (((e*∫ t in (0:ℝ)..1, ⟪v,A (x+t • v)⟫ : ℝ):ℂ)*Complex.I)

theorem chordPhase_norm (e : ℝ) (A : OSFourSpace → OSFourSpace) (x v : OSFourSpace) :
    ‖chordPhase e A x v‖=1 := by simp [chordPhase,Complex.norm_exp]

/-- Initial point and reduced displacement range over one period cell
each. The upper bound is uniform in the background and electric charge. -/
theorem wilson_lift_hs_upper (b : NormalReciprocalBasis) :
    ∃ C c : ℝ, 0≤C ∧ 0<c ∧ ∀ σ : ℝ, 0<σ → σ≤1 → ∀ (e : ℝ) (A : OSFourSpace → OSFourSpace),
      (∫⁻ x in ZSpan.fundamentalDomain b, ∫⁻ z in ZSpan.fundamentalDomain b,
        ‖phasedSpin (b := b) σ (fun k z => chordPhase e A x ((k:OSFourSpace)+z)) z‖ₑ^2) ≤
      volume (ZSpan.fundamentalDomain b) * ENNReal.ofReal (liftDiagonal σ*(1+C*exp (-c/σ^2))) := by
  obtain ⟨C,c,hC,hc,H⟩ := full_lift_upper b
  refine ⟨C,c,hC,hc,fun σ hσ h₁ e A => ?_⟩
  let S := ZSpan.fundamentalDomain b
  have h (x) := (lintegral_mono (μ := volume.restrict S) (fun z =>
    pow_le_pow_left' (phased_spin_le (b := b) hσ (fun k z => chordPhase e A x ((k:OSFourSpace)+z))
      (fun _ _ => chordPhase_norm ..) z) 2)).trans (H σ hσ h₁)
  apply (lintegral_mono h).trans_eq
  simp [mul_comm]

end UV.HeatLinkMarks
