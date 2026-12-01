import UV.HeatLinkPhotonCutoff

/-! Polynomial bounds for the actual marked charged loop. The transfer cost
is explicit, so it can be paid from the sewn photon moment in a finite routing. -/

noncomputable section
open MeasureTheory Real Filter Set UV.SectorPlane
open scoped Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks

def Vertex.transferSize {n} (v : Vertex n) := 1+‖v.incoming‖+∑ j, ‖v.transfers j‖

theorem cube_shift_size {n} (v : Vertex n) :
    ∀ᵐ t ∂twoBandPathFractions (n+1), 1+‖chordShift v.incoming v.transfers t‖≤v.transferSize := by
  have hall : ∀ᵐ t ∂twoBandPathFractions (n+1), ∀ i, t i ∈ Icc (0:ℝ) 1 := by
    apply eventually_all.mpr
    intro i
    exact Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hall] with t ht
  apply (add_le_add_left (norm_add_le ..) 1).trans
  rw [Vertex.transferSize,add_assoc]
  gcongr
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_of_nonneg (ht i).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (ht i).2

/-- Unshifted momentum decay for every positive width. At large width the
number of photon marks determines the prefactor. -/
theorem charged_contact_moment_all_widths (n L : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : Vertex n) (σ : ℝ), 0<σ → ∀ k : OSFourSpace,
    (1+‖k‖)^L * ‖v.contact σ k‖ ≤ C*σ^n*((min σ 1)^L)⁻¹*v.transferSize^L := by
  obtain ⟨C,hC,H⟩ := marked_decay n L
  refine ⟨C,hC,fun v σ hσ k => ?_⟩
  let δ := min σ 1
  have hδ : 0<δ := lt_min hσ zero_lt_one
  have h1 : δ≤1 := min_le_right ..
  let S := v.transferSize
  let D := C*σ^n*(δ^L)⁻¹*S^L
  have hS : 0≤S := by dsimp [S,Vertex.transferSize]; positivity
  have hK : 0<(1+‖k‖)^L := by positivity
  let f := fun t => mark σ v.directions (k+chordShift v.incoming v.transfers t)
  have hpt : ∀ᵐ t ∂twoBandPathFractions (n+1), ‖f t‖ ≤ D/((1+‖k‖)^L) := by
    filter_upwards [cube_shift_size v] with t ht
    let s := chordShift v.incoming v.transfers t
    have ht' : 1+‖s‖≤S := ht
    have hk := (norm_sub_le (k+s) s)
    rw [add_sub_cancel_right] at hk
    have htriangle : δ*(1+‖k‖)≤(1+‖σ • (k+s)‖)*S := by
      rw [norm_smul,Real.norm_of_nonneg hσ.le]
      have hks := mul_le_mul_of_nonneg_left hk hδ.le
      have hsc := mul_le_mul_of_nonneg_right (show δ≤σ from min_le_left ..) (norm_nonneg (k+s))
      have hss := mul_le_of_le_one_left (norm_nonneg s) h1
      nlinarith only [h1,hsc,hks,hss,mul_nonneg (mul_nonneg hσ.le (norm_nonneg (k+s))) (norm_nonneg s),
        mul_le_mul_of_nonneg_left ht' (show 0≤1+σ*‖k+s‖ by positivity)]
    have hp := pow_le_pow_left₀ (mul_nonneg hδ.le (by positivity)) htriangle L
    rw [mul_pow,mul_pow] at hp
    have hm := H σ hσ v.directions (k+s)
    rw [le_div_iff₀ hK]
    rw [show D=C*σ^n*S^L/δ^L by dsimp [D]; ring,le_div_iff₀' (pow_pos hδ L)]
    calc
      _ = (δ^L*(1+‖k‖)^L)*‖f t‖ := by ring
      _ ≤ ((1+‖σ • (k+s)‖)^L*S^L)*‖f t‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = ((1+‖σ • (k+s)‖)^L*‖f t‖)*S^L := by ring
      _ ≤ C*σ^n*S^L := mul_le_mul_of_nonneg_right hm (pow_nonneg hS _)
  have hb := norm_integral_le_of_norm_le_const (μ := twoBandPathFractions (n+1)) (f := f) hpt
  simp only [measureReal_univ_eq_one,mul_one] at hb
  exact (le_div_iff₀' hK).mp hb

/-- A fixed unshifted momentum weight, using at most L inverse powers
of the width. The shift loss is uniform on the full contact cube. -/
theorem charged_contact_moment (n L : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : Vertex n) (σ : ℝ), 0<σ → σ≤1 → ∀ k : OSFourSpace,
    (1+‖k‖)^L * ‖v.contact σ k‖ ≤ C*(σ^L)⁻¹*v.transferSize^L := by
  obtain ⟨C,hC,H⟩ := charged_contact_moment_all_widths n L
  refine ⟨C,hC,fun v σ hσ h₁ k => ?_⟩
  have h := H v σ hσ k
  rw [min_eq_left h₁] at h
  apply h.trans
  have size : 0≤v.transferSize := by unfold Vertex.transferSize; positivity
  gcongr
  exact mul_le_of_le_one_right hC (pow_le_one₀ hσ.le h₁)

/-- One weighted circulation in an ordered spin trace. The residual
sixth-power packet is summable on the four-dimensional reciprocal lattice. -/
theorem charged_cycle_moment (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) (a M : ℕ)
    {l : ℕ} (n : Fin l → ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ σ : ℝ, 0<σ → σ≤1 → ∀ (v₀ : Vertex a)
    (v : (i : Fin l) → Vertex (n i)) (k : OSFourSpace),
    (1+‖k‖)^M*‖cycle v₀ v m σ k‖ ≤ D*(σ^(M+6))⁻¹*v₀.transferSize^(M+6)*normalPacketWeight k := by
  obtain ⟨C,hC,H⟩ := charged_contact_moment a (M+6)
  obtain ⟨K,hK,HK⟩ := chain_uniform b hm n
  let A := 4*(m⁻¹*K)
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨A*C,mul_nonneg hA hC,fun σ hσ h₁ v₀ v k => ?_⟩
  have hk := (HK σ hσ v k).trans (mul_le_of_le_one_right hK (pow_le_one₀ hσ.le h₁))
  have hb : ‖v₀.block m σ k‖ ≤ m⁻¹*‖v₀.contact σ k‖ :=
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (propagator_norm hm σ _) (norm_nonneg _))
  have hnorm : ‖cycle v₀ v m σ k‖ ≤ A*‖v₀.contact σ k‖ := by
    apply (wilson_trace_le_opnorm _).trans
    apply (mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
      (mul_le_mul hb hk (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hm.le) (norm_nonneg _)))) (by norm_num : (0:ℝ)≤4)).trans_eq
    dsimp only [A]; ring
  rw [normalPacketWeight,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = (1+‖k‖)^(M+6)*‖cycle v₀ v m σ k‖ := by rw [pow_add]; ring
    _ ≤ (1+‖k‖)^(M+6)*(A*‖v₀.contact σ k‖) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = A*((1+‖k‖)^(M+6)*‖v₀.contact σ k‖) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (H v₀ σ hσ h₁ k) hA).trans_eq (by ring)

end UV.HeatLinkMarks
