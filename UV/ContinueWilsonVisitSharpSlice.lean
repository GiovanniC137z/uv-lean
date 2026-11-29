import UV.ContinueWilsonVisitSlice

/-! A cube of genuine transverse lattice momenta detects the borderline
power at small depth and forces divergence at the zero-length atom. -/

noncomputable section
open Real Finset
open scoped ENNReal
open UV.SectorPlane
namespace UV

private def positiveCube (N : ℕ) : Finset OrderedHopWinding :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (1:ℤ) (N:ℤ)

private theorem positiveCube_card (N : ℕ) : (positiveCube N).card = N^3 := by
  have h : (Finset.Icc (1:ℤ) (N:ℤ)).card = N := by rw [Int.card_Icc]; omega
  simp [positiveCube,Fintype.card_piFinset,h]

private theorem cube_energy {N : ℕ} {k : OrderedHopWinding} (hk : k ∈ positiveCube N) :
    k ≠ 0 ∧ ‖wilsonSliceMomentum k‖^2 ≤ 3*(N:ℝ)^2 := by
  have h := Fintype.mem_piFinset.mp hk
  have hc (i) : 1 ≤ k i ∧ k i ≤ (N:ℤ) := Finset.mem_Icc.mp (h i)
  constructor
  · intro he; have hd := (hc 0).1; simp [he] at hd
  · rw [EuclideanSpace.norm_sq_eq,show 3*(N:ℝ)^2 = ∑ _ : Fin 3, (N:ℝ)^2 by simp]
    apply sum_le_sum
    intro i _
    change ‖(1:ℝ)*(k i:ℝ)‖^2 ≤ _
    rw [one_mul,Real.norm_eq_abs,sq_abs]
    apply pow_le_pow_left₀ (by exact_mod_cast show 0 ≤ k i by have := hc i; omega) (by exact_mod_cast (hc i).2)

theorem wilson_slice_cube_lower {L : ℝ} (hL : 0≤L) {N : ℕ} (hN : 0<N) :
    ENNReal.ofReal (exp (-2)*N / (6*(1+3*L*N^2))) ≤ wilsonSliceBudget L := by
  let c := exp (-2) / ((6*(N:ℝ)^2)*(1+3*L*N^2))
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hterm (k) (hk : k ∈ positiveCube N) : ENNReal.ofReal c ≤ wilsonSliceWeight L k := by
    obtain ⟨hk', hzN⟩ := cube_energy hk
    rw [wilsonSliceWeight,if_neg hk']
    apply ENNReal.ofReal_le_ofReal
    let z := ‖wilsonSliceMomentum k‖^2
    have hgap : 1 ≤ ‖wilsonSliceMomentum k‖ := ordered_torus_gap zero_lt_one (fun _ => le_rfl) hk'
    have hz : 0 < z := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hgap)
    have hzN' : z ≤ 3*(N:ℝ)^2 := hzN
    apply le_trans _ (div_le_div_of_nonneg_right (wilson_visit_factor_bounds hL hz.le).1 (by positivity : 0 ≤ 2*z))
    rw [div_div]
    dsimp [c]
    apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    rw [mul_comm (1+L*z)]
    exact mul_le_mul (by linarith) (by nlinarith [mul_le_mul_of_nonneg_left hzN' hL]) (by positivity) (by positivity)
  calc
    _ = ∑ _ ∈ positiveCube N, ENNReal.ofReal c := by
      rw [sum_const,nsmul_eq_mul,positiveCube_card,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      dsimp [c]
      field_simp
    _ ≤ _ := (sum_le_sum hterm).trans (ENNReal.sum_le_tsum _)

theorem wilson_slice_at_zero : wilsonSliceBudget 0 = ∞ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨N,hN⟩ := exists_nat_gt (6*((r:ℝ)+1)/exp (-2))
  have hp := exp_pos (-2:ℝ)
  have hNr : 0 < (N:ℝ) := lt_trans (by positivity) hN
  have hh := wilson_slice_cube_lower (L := 0) le_rfl (by exact_mod_cast hNr : 0<N)
  simp only [mul_zero,zero_mul,add_zero,mul_one] at hh
  apply le_trans _ hh
  rw [←ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  rw [div_lt_iff₀ hp] at hN
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<6)]
  linarith [mul_comm (N:ℝ) (exp (-2))]

theorem wilson_slice_lower {L : ℝ} (hL : 0<L) (hL₁ : L≤1) :
    ENNReal.ofReal (exp (-2)/(48*√L)) ≤ wilsonSliceBudget L := by
  let a := √L
  have ha : 0<a := sqrt_pos.mpr hL
  have ha' : a≤1 := (sqrt_le_one.mpr hL₁)
  have ha2 : a^2 = L := sq_sqrt hL.le
  let N := ⌊a⁻¹⌋₊
  have hinv : 1≤a⁻¹ := (one_le_inv₀ ha).mpr ha'
  have hN : 0<N := Nat.floor_pos.mpr hinv
  have hN₁ : (N:ℝ) ≤ a⁻¹ := Nat.floor_le (inv_nonneg.mpr ha.le)
  have hN₂ : a⁻¹ < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hNa : (N:ℝ)*a ≤ 1 := by simpa only [one_div] using (le_div_iff₀ ha).mp (show (N:ℝ) ≤ 1/a by simpa only [one_div] using hN₁)
  have h2Na : 1 ≤ 2*((N:ℝ)*a) := by
    have h := (inv_le_iff_one_le_mul₀ ha).mp (hN₂.le.trans (by linarith : (N:ℝ)+1 ≤ 2*N))
    nlinarith
  have hsmall : L*N^2 ≤ 1 := by
    rw [←ha2,show a^2*(N:ℝ)^2 = ((N:ℝ)*a)^2 by ring]
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)*a) hNa 2
  apply le_trans _ (wilson_slice_cube_lower hL.le hN)
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hh : 6*(1+3*L*N^2) ≤ 48*(N*a) := by nlinarith
  change exp (-2)*(6*(1+3*L*N^2)) ≤ (exp (-2)*N)*(48*a)
  nlinarith [mul_le_mul_of_nonneg_left hh (exp_pos (-2)).le]

end UV
