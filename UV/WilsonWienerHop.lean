import UV.WilsonWienerWindow
import UV.ContinueWilsonFreeDecay

/-! The two oriented Wilson translations are shifted absolutely convergent
matrix Fourier series. Their coefficient budget is independent of the
charged Fourier mode. -/

noncomputable section
open Real Set AddCircle
open scoped Matrix.Norms.L2Operator
namespace UV

private def hopCoefficient (c : ℤ → ℂ) (j : Fin 4) (σ w : ℝ) (n : ℤ) : DiracMatrix :=
  ((((σ:ℂ)/2)*c n) • euclideanGamma j) - (if n=0 then ((w/2:ℝ):ℂ) • 1 else 0)

private theorem oriented_series {c : ℤ → ℂ} {h : ℝ}
    (cSum : HasSum (fun n => c n * fourier n ((h/(2*π):ℝ):UnitAddCircle)) (h:ℂ)⁻¹)
    (j : Fin 4) (σ w : ℝ) (k : ℤ) :
    HasSum (fun n => fourier (n+k) ((h/(2*π):ℝ):UnitAddCircle) • hopCoefficient c j σ w n)
      (fourier k ((h/(2*π):ℝ):UnitAddCircle) • wilsonVisitSpin j σ h w) := by
  let x : UnitAddCircle := ((h/(2*π):ℝ):UnitAddCircle)
  let a : ℂ := (σ:ℂ)/2
  let W : DiracMatrix := ((w/2:ℝ):ℂ) • 1
  have base := (cSum.mul_left a).smul_const (euclideanGamma j)
  have spin : a*(h:ℂ)⁻¹ = ((σ/(2*h):ℝ):ℂ) := by dsimp [a]; push_cast; ring
  have res := (base.sub (hasSum_ite_eq (0:ℤ) W)).const_smul (fourier k x)
  rw [spin] at res
  convert res using 1
  funext n
  rw [fourier_add,hopCoefficient,smul_sub,smul_smul]
  dsimp only [x,a,W]
  rw [smul_sub,smul_smul]
  congr 1
  · congr 1; ring
  · split_ifs with hn
    · subst n; simp
    · simp

private theorem coefficient_budget (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖))
    (j : Fin 4) (σ w : ℝ) :
    Summable (fun n => ‖hopCoefficient c j σ w n‖) ∧
      (∑' n, ‖hopCoefficient c j σ w n‖) ≤
        ‖(σ:ℂ)/2‖ * ‖euclideanGamma j‖ * (∑' n, ‖c n‖) + |w/2| := by
  let a := ‖(σ:ℂ)/2‖ * ‖euclideanGamma j‖
  have bound (n : ℤ) : ‖hopCoefficient c j σ w n‖ ≤ a*‖c n‖ + (if n=0 then |w/2| else 0) := by
    unfold hopCoefficient
    apply (norm_sub_le _ _).trans
    dsimp only [a]
    rw [norm_smul,norm_mul,mul_right_comm]
    by_cases hn : n=0
    · simp [hn,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_div]
    · simp [hn]
  have h := (hc.hasSum.mul_left a).add (hasSum_ite_eq (0:ℤ) |w/2|)
  have ht := Summable.of_nonneg_of_le (fun n => norm_nonneg _) bound h.summable
  exact ⟨ht,(ht.tsum_le_tsum bound h.summable).trans_eq h.tsum_eq⟩

private theorem phase (k : ℤ) (h : ℝ) :
    fourier k ((h/(2*π):ℝ):UnitAddCircle) = Complex.exp ((((k:ℝ)*h:ℝ):ℂ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

/-- The full unmarked free hop is the sum of the eight shifted axis
series. A common bound works for the absolute matrix coefficients of
each orientation, including overlapping frequencies at k=0. -/
theorem wilson_free_hop_wiener_series (w : ℝ) :
    ∃ (C : ℝ) (a : Fin 4 → Bool → ℤ → DiracMatrix), 0 ≤ C ∧
      (∀ j σ, Summable (fun n => ‖a j σ n‖) ∧ (∑' n, ‖a j σ n‖) ≤ C) ∧
      ∀ (k : Fin 4 → ℤ) (h : Fin 4 → ℝ), (∀ j, h j ∈ Icc (1:ℝ) 2) →
        wilsonFreeHop w k h = ∑ j, ((∑' n : ℤ, fourier (n+k j) (((h j)/(2*π):ℝ):UnitAddCircle) • a j true n) +
          (∑' n : ℤ, fourier (n-k j) (((h j)/(2*π):ℝ):UnitAddCircle) • a j false n)) := by
  obtain ⟨c,hc,win⟩ := wilson_wiener_reciprocal_window
  let a := fun j (σ : Bool) => hopCoefficient c j (if σ then 1 else -1) w
  let B := (∑ j : Fin 4, ‖euclideanGamma j‖) * (∑' n, ‖c n‖) + |w/2|
  refine ⟨B,a,by dsimp [B]; positivity,?_,?_⟩
  · intro j σ
    have H := coefficient_budget c hc j (if σ then 1 else -1) w
    have hΓ := Finset.single_le_sum (f := fun i : Fin 4 => ‖euclideanGamma i‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ j)
    refine ⟨H.1,H.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (tsum_nonneg (fun _ => norm_nonneg _))) _)⟩
    apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hΓ
    cases σ <;> norm_num [norm_div]
  · intro k h hh
    unfold wilsonFreeHop
    apply Finset.sum_congr rfl
    intro j _
    have hp := (oriented_series (win _ (hh j)) j 1 w (k j)).tsum_eq
    have hm := (oriented_series (win _ (hh j)) j (-1) w (-(k j))).tsum_eq
    simp only [a,Bool.false_eq_true,if_false,if_true,sub_eq_add_neg]
    rw [hp,hm,phase,phase]
    simpa [Int.cast_neg] using (wilson_two_hop_characters j ((k j:ℝ)*h j) (h j) w).symm

end UV
