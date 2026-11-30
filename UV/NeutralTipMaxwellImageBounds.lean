import UV.NeutralTipMaxwellPoisson
import UV.NeutralTipMaxwellSubordination

/-! Small-heat-width image bounds and large-width nonzero-mode estimates,
uniform on a ball inside the spatial injectivity radius. -/
noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
open UV.SectorPlane
namespace UV.NeutralTipMaxwell

def flatHeat (d w : ℝ) (x : Spatial) :=
  (sqrt π/(w*d))^3*exp (-(‖x‖^2)/(4*w^2))

private theorem gaussian_sum {d A : ℝ} (hd : 0<d) (hA : 0<A) :
    Summable (fun k => exp (-(A*‖orderedTorusMomentum (fun _ => d) k‖^2))) := by
  obtain ⟨_,_,h⟩ := ordered_torus_gaussian_shift (δ := fun _ => d) (fun _ => hd) hA
  simpa only [mul_one,add_zero,neg_mul] using (h 1 zero_lt_one le_rfl 0).1

private theorem momentum_zero (δ : Fin 3 → ℝ) : orderedTorusMomentum δ 0=0 := by
  ext i; simp [orderedTorusMomentum]

private theorem except_zero {f : OrderedHopWinding → ℝ} (hf : Summable f) :
    HasSum (fun k => if k=0 then 0 else f k) ((∑' k, f k)-f 0) := by
  apply (hf.hasSum.sub (hasSum_ite_eq 0 (f 0))).congr_fun
  intro k; by_cases h : k=0 <;> simp [h]

theorem heat_wave_remove_constant {d w : ℝ} (hd : 0<d) (hw : 0<w) (x : Spatial) :
    HasSum (nonzeroHeatWave (fun _ => d) x w) ((∑' k, heatWave d w x k)-1) := by
  have sum : Summable (heatWave d w x) := by
    apply Summable.of_norm
    apply (gaussian_sum hd (sq_pos_of_pos hw)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    simp only [heatWave,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  have zero : heatWave d w x 0=1 := by simp [heatWave,momentum_zero]
  have ex := except_zero sum
  rw [zero] at ex
  exact ex

/-- At widths at most one, nonzero images retain a uniform exponential
separation from the observation ball. The resulting 1/w³ prefactor is
integrable against that Gaussian tail at the origin. -/
theorem small_heat_remainder {d : ℝ} (hd : 0<d) :
    let L := 2*π/d
    ∃ Q : ℝ, 0≤Q ∧ ∀ {w : ℝ}, 0<w → w≤1 → ∀ x : Spatial, ‖x‖≤L/2 →
      |(∑' k, nonzeroHeatWave (fun _ => d) x w k)-flatHeat d w x| ≤
        1+Q*(exp (-(L^2/32)/w^2)/w^3) := by
  intro L
  have hL : 0<L := by dsimp [L]; positivity
  let P := orderedTorusMomentum (fun _ => L)
  let g := fun k => exp (-((1/32:ℝ)*‖P k‖^2))
  have sg : Summable g := gaussian_sum hL (by norm_num)
  let Q := (sqrt π/d)^3*(∑' k, g k)
  have q0 : 0≤Q := mul_nonneg (by positivity) (tsum_nonneg fun _ => (exp_pos _).le)
  refine ⟨Q,q0,?_⟩
  intro w hw hw1 x hx
  let a := exp (-(L^2/32)/w^2)
  have major (k : OrderedHopWinding) :
      (if k=0 then 0 else heatImage d w x k) ≤ a*g k := by
    by_cases hk : k=0
    · rw [if_pos hk]; exact mul_nonneg (exp_pos _).le (exp_pos _).le
    rw [if_neg hk]
    have gap : L ≤ ‖P k‖ := ordered_torus_gap hL (fun _ => le_rfl) hk
    have half : ‖P k‖/2 ≤ ‖P k-x‖ := by
      have tri := norm_sub_norm_le (P k) x
      linarith
    have square := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (by norm_num : 0≤(2:ℝ))) half 2
    have Lsq := pow_le_pow_left₀ hL.le gap 2
    have w2 : w^2 ≤ 1 := by simpa using pow_le_pow_left₀ hw.le hw1 2
    change exp (-(‖P k-x‖^2)/(4*w^2)) ≤ exp _ * exp _
    rw [←exp_add,exp_le_exp]
    field_simp
    nlinarith [mul_le_of_le_one_right (sq_nonneg ‖P k‖) w2]
  obtain ⟨sI,poisson⟩ := heat_poisson_three hd hw x
  have img := except_zero sI
  have cap := img.summable.tsum_le_tsum major (sg.mul_left a)
  rw [img.tsum_eq,tsum_mul_left] at cap
  have nn : 0 ≤ (∑' k, heatImage d w x k)-heatImage d w x 0 := by
    rw [←img.tsum_eq]; apply tsum_nonneg; intro k; split <;> first | exact le_rfl | exact (exp_pos _).le
  have central : heatImage d w x 0 = exp (-(‖x‖^2)/(4*w^2)) := by simp [heatImage,momentum_zero]
  have c0 : 0 ≤ (sqrt π/(w*d))^3 := by positivity
  rw [(heat_wave_remove_constant hd hw x).tsum_eq,poisson,flatHeat,←central]
  let S := ∑' k, heatImage d w x k
  let C := (sqrt π/(w*d))^3
  change |C*S-1-C*heatImage d w x 0|≤_
  rw [show C*S-1-C*heatImage d w x 0 = C*(S-heatImage d w x 0)-1 by ring]
  calc _ ≤ |C*(S-heatImage d w x 0)|+|(1:ℝ)| := abs_sub _ _
    _ ≤ 1+C*(a*(∑' k,g k)) := by
      rw [abs_of_nonneg (mul_nonneg c0 nn),abs_one,add_comm]; gcongr
    _ = _ := by dsimp [C,a,Q]; ring

/-- For widths above one the spectral gap controls every mean-zero
Fourier mode by a summable fixed Gaussian times exp(−w² d²/2). -/
theorem large_heat_remainder {d : ℝ} (hd : 0<d) :
    ∃ B : ℝ, 0≤B ∧ ∀ {w : ℝ}, 1≤w → ∀ x : Spatial,
      |(∑' k, nonzeroHeatWave (fun _ => d) x w k)-flatHeat d w x| ≤
        B*exp (-(d^2/2)*w^2)+(sqrt π/d)^3/w^3 := by
  let P := orderedTorusMomentum (fun _ => d)
  let g := fun k => exp (-((1/2:ℝ)*‖P k‖^2))
  have sg : Summable g := gaussian_sum hd (by norm_num)
  refine ⟨∑' k,g k,tsum_nonneg (fun _ => (exp_pos _).le),?_⟩
  intro w hw x
  have wp : 0<w := lt_of_lt_of_le zero_lt_one hw
  let a := exp (-(d^2/2)*w^2)
  have major (k) : ‖nonzeroHeatWave (fun _ => d) x w k‖ ≤ a*g k := by
    by_cases hk : k=0
    · simp only [nonzeroHeatWave,if_pos hk,norm_zero]; exact mul_nonneg (exp_pos _).le (exp_pos _).le
    have gap : d ≤ ‖P k‖ := ordered_torus_gap hd (fun _ => le_rfl) hk
    have sq := pow_le_pow_left₀ hd.le gap 2
    have w2 : 1 ≤ w^2 := one_le_pow₀ hw
    dsimp only [nonzeroHeatWave]; rw [if_neg hk,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans
    dsimp [a,g]; rw [←exp_add,exp_le_exp]
    change -(w^2*‖P k‖^2) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg w),
      le_mul_of_one_le_left (sq_nonneg ‖P k‖) w2]
  have bound := norm_tsum_le_tsum_norm ((sg.mul_left a).of_nonneg_of_le (fun _ => norm_nonneg _) major)
  have majorSum := ((sg.mul_left a).of_nonneg_of_le (fun _ => norm_nonneg _) major).tsum_le_tsum major (sg.mul_left a)
  rw [tsum_mul_left] at majorSum
  have flat : |flatHeat d w x|≤(sqrt π/d)^3/w^3 := by
    dsimp [flatHeat]; rw [abs_of_nonneg (by positivity)]
    apply (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans_eq
    ring
  apply (abs_sub _ _).trans
  apply add_le_add _ flat
  rw [←Real.norm_eq_abs,mul_comm]
  exact bound.trans majorSum

end UV.NeutralTipMaxwell
