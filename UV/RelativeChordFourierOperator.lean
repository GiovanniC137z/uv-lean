import UV.RelativeChordFourierCell
import UV.RelativeChordEndpoint

/-! The measured position-space relative endpoint as a square-kernel
operator, with estimates for its actual normalized Fourier columns. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Set Real Filter UV.HeatLinkMarks UV.SectorPlane.WilsonKernel
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace
open private output_mem row_norm from UV.ContinueWilsonKernelOperator

private theorem entry_meas (b : NormalReciprocalBasis) {σ : ℝ} (hs : 0<σ) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (i j : Fin 4) :
    Measurable (fun p : OSFourSpace × OSFourSpace => relativeChordEndpoint b σ e A p.1 p.2 (i,j)) := by
  exact (endpoint_entry_measurable b hs e hA i j).sub (endpoint_entry_measurable b hs 0 hA i j)

private theorem entry_cost (b : NormalReciprocalBasis) :
    ∃ B : ℝ, 0<B ∧ ∀ σ∈Ioc (0:ℝ) 1, ∀ e {A : OSFourSpace → OSFourSpace}, Continuous A →
      ∀ i j : Fin 4, (∫⁻ p : OSFourSpace × OSFourSpace, ‖relativeChordEndpoint b σ e A p.1 p.2 (i,j)‖ₑ^2
        ∂(cellVolume b).prod (cellVolume b)) ≤ ENNReal.ofReal (B/σ^6) := by
  obtain ⟨C,hC,H⟩ := relative_chord_endpoint_square b
  refine ⟨cellSize b*C,mul_pos (cellSize_pos b) hC,?_⟩
  intro σ hs e A hA i j
  rw [lintegral_prod _ ((entry_meas b hs.1 e hA i j).enorm.pow_const 2).aemeasurable]
  apply (lintegral_mono fun x => lintegral_mono fun y => pow_le_pow_left' (show
    ‖relativeChordEndpoint b σ e A x y (i,j)‖ₑ ≤ ‖relativeChordEndpoint b σ e A x y‖ₑ by
    rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ _)) 2).trans
  apply (H σ hs e A).trans_eq
  rw [mul_div_assoc,ENNReal.ofReal_mul (cellSize_pos b).le,
    cellSize,measureReal_def,ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne]

def relativeSquareKernel (b : NormalReciprocalBasis) {σ : ℝ} (hs : σ∈Ioc (0:ℝ) 1) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (i j : Fin 4) : SquareKernel OSFourSpace (cellVolume b) where
  val x y := relativeChordEndpoint b σ e A x y (i,j)
  measurable := entry_meas b hs.1 e hA i j
  square := by
    obtain ⟨B,_,H⟩ := entry_cost b
    refine ⟨((entry_meas b hs.1 e hA i j).norm.pow_const 2).aestronglyMeasurable,?_⟩
    apply hasFiniteIntegral_iff_enorm.mpr
    simpa only [enorm_pow,enorm_norm] using (H σ hs e hA i j).trans_lt ENNReal.ofReal_lt_top

/-- Square mass before applying the free inverse, in unnormalized
position cell volume. The constant depends only on the period cell. -/
theorem relative_chord_kernel_mass (b : NormalReciprocalBasis) :
    ∃ B : ℝ, 0<B ∧ ∀ σ (hs : σ∈Ioc (0:ℝ) 1), ∀ e {A : OSFourSpace → OSFourSpace}
      (hA : Continuous A) (i j : Fin 4), squareMass (cellVolume b) (relativeSquareKernel b hs e hA i j) ≤ B/σ^6 := by
  obtain ⟨B,hB,H⟩ := entry_cost b
  refine ⟨B,hB,?_⟩
  intro σ hs e A hA i j
  let K := relativeSquareKernel b hs e hA i j
  apply (ENNReal.ofReal_le_ofReal_iff (div_nonneg hB.le (pow_nonneg hs.1.le _))).mp
  rw [squareMass,ofReal_integral_eq_lintegral_ofReal K.square (ae_of_all _ fun _ => sq_nonneg _)]
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm] using H σ hs e hA i j

/-- A single normalized Fourier wave costs at most the squared row
budget, independent of the incoming momentum, real charge and field. -/
theorem relative_chord_kernel_column (b : NormalReciprocalBasis) {σ : ℝ} (hs : σ∈Ioc (0:ℝ) 1)
    (e : ℝ) {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (i j : Fin 4) (q : OSFourSpace) :
    ‖operator (cellVolume b) (relativeSquareKernel b hs e hA i j) (cellMode b q)‖^2 ≤
      (4*Gamma (5/2))^2/σ^2 := by
  let μ := cellVolume b
  let K := relativeSquareKernel b hs e hA i j
  let v := cellMode b q
  let a := (sqrt (cellSize b))⁻¹
  have ha : 0<a := inv_pos.mpr (sqrt_pos.mpr (cellSize_pos b))
  let c := fun x => ∫ y, phase q y*relativeChordEndpoint b σ e A x y (i,j) ∂μ
  have hv : (fun x => operator μ K v x) =ᵐ[μ] fun x => (a:ℂ)*c x := by
    filter_upwards [operator_coe μ K v] with x hx
    rw [hx,show (a:ℂ)*c x=∫ y,(a:ℂ)*(phase q y*relativeChordEndpoint b σ e A x y (i,j)) ∂μ from (integral_const_mul ..).symm]
    apply integral_congr_ae
    filter_upwards [cellMode_coe b q] with y hy
    change relativeChordEndpoint b σ e A x y (i,j)*cellMode b q y=_
    rw [hy]; unfold normalizedWave; dsimp only [a]; ring
  have hh := (relative_chord_column_budget b hs.1 e hA (phase q) (by unfold phase; fun_prop) (phase_norm q) i j).2
  have hΓ := Gamma_pos_of_pos (by norm_num : 0<(5/2:ℝ))
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [l2_norm_square_lintegral]
  have hn : (fun x => ENNReal.ofReal (‖operator μ K v x‖^2)) =ᵐ[μ] fun x =>
      ENNReal.ofReal (a^2)*‖c x‖ₑ^2 := hv.mono fun x hx => by
    change operator μ K v x = _ at hx
    change ENNReal.ofReal (‖operator μ K v x‖^2) = _
    rw [hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,mul_pow,ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  rw [lintegral_congr_ae hn,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul_left' hh (ENNReal.ofReal (a^2))).trans_eq
  have vol : volume (ZSpan.fundamentalDomain b)=ENNReal.ofReal (cellSize b) :=
    (ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne).symm
  rw [vol,show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num),
    ←ENNReal.ofReal_pow (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hΓ.le) hs.1.le)),←ENNReal.ofReal_mul (cellSize_pos b).le,←ENNReal.ofReal_mul (sq_nonneg _)]
  have av : a^2*cellSize b=1 := by rw [show a^2=((sqrt (cellSize b))^2)⁻¹ by simp [a],sq_sqrt (cellSize_pos b).le,inv_mul_cancel₀ (cellSize_pos b).ne']
  congr 1; rw [←mul_assoc,av,one_mul]; ring

/-- Bessel's inequality on the incoming modes bounds all columns of
one square-integrable kernel on any finite measure space. -/
theorem square_kernel_family {X I : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : SquareKernel X μ) (u : I → Lp ℂ 2 μ) (hu : Orthonormal ℂ u) :
    Summable (fun k => ‖operator μ K (u k)‖^2) ∧ (∑' k, ‖operator μ K (u k)‖^2) ≤ squareMass μ K := by
  have finite (s : Finset I) : (∑ k∈s, ‖operator μ K (u k)‖^2) ≤ squareMass μ K := by
    simp_rw [l2_norm_square μ]
    have hi k : Integrable (fun x => ‖operator μ K (u k) x‖^2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    rw [←integral_finset_sum s (fun k _ => hi k),squareMass,integral_prod _ K.square]
    apply integral_mono_ae (integrable_finset_sum _ (fun k _ => hi k)) K.square.integral_prod_left
    · filter_upwards [row_norm μ K, (eventually_all_finset s).mpr (fun k _ => (output_mem μ K (u k)).coeFn_toLp)] with x hx h
      calc
        _ = ∑ k∈s, ‖inner ℂ (u k) (row μ K x)‖^2 := by
          apply Finset.sum_congr rfl; intro k hk
          rw [show operator μ K (u k) x = inner ℂ (row μ K x) (u k) from h k hk,norm_inner_symm]
        _ ≤ _ := (hu.sum_inner_products_le (s:=s) (row μ K x)).trans_eq hx
  have sm := summable_of_sum_le (fun _ => sq_nonneg _) finite
  exact ⟨sm,sm.tsum_le_of_sum_le finite⟩

end UV.RelativeSoft
