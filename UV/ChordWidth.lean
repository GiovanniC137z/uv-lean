import UV.ChordDilation

/-! The mass, width and torus transform simultaneously. This identifies the
unrestricted physical spin matrix at width Lσ with the one in units L. -/
noncomputable section
namespace UV.RelativeSoft
open Filter MeasureTheory Set Real Matrix UV.HeatLinkMarks UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ENNReal Topology ComplexConjugate Matrix.Norms.L2Operator


open scoped Pointwise RealInnerProductSpace
namespace ChordUnits
local notation "V" => OSFourSpace
variable {d L σ : ℝ}

theorem phase_scale (q : V) (L : ℝ) (x : V) : phase (L • q) x = phase q (L • x) := by
  simp [phase,real_inner_smul_left,real_inner_smul_right]

theorem lifted_scale (hl : 0<L) (hs : 0<σ) (q : V) (e : ℝ) (A : V → V) (x : V) (i j : Fin 4) :
    (∫ z,phase (L • q) z * liftedEntry σ e (rescale L A) x z i j) =
    (L:ℂ)*(∫ z,phase q z * liftedEntry (L*σ) e A (L • x) z i j) := by
  let f := fun z : V => phase q z * liftedEntry (L*σ) e A (L • x) z i j
  have r : (∫ z,f (L • z)) = (L^4)⁻¹ • (∫ z,f z) := by
    simpa using Measure.integral_comp_smul_of_nonneg volume f L (hR:=hl.le)
  calc
    _ = (L:ℂ)^5 * (∫ z,f (L • z)) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [phase_scale,scaled_lift hl hs]; unfold f; ring
    _ = _ := by
      rw [r,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,←mul_assoc]
      congr 1
      field_simp

theorem cell (hd : 0<d) (hl : 0<L) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V → E) :
    (∫ x,f (L • x) ∂cellVolume (boxBasis (mul_pos hl hd))) =
    (L^4)⁻¹ • (∫ x,f x ∂cellVolume (boxBasis hd)) := by
  have eq : L • ZSpan.fundamentalDomain (boxBasis (mul_pos hl hd)) = ZSpan.fundamentalDomain (boxBasis hd) := by
    rw [←box hd hl,←ZSpan.map_fundamentalDomain]
    rfl
  unfold cellVolume
  rw [Measure.setIntegral_comp_smul_of_pos _ _ _ hl,eq]
  simp

theorem wave (hd : 0<d) (hl : 0<L) (k : TorusMode) (x : V) :
    normalizedWave (boxBasis (mul_pos hl hd)) (boxMomentum (L*d) k) x =
    (L:ℂ)^2 * normalizedWave (boxBasis hd) (boxMomentum d k) (L • x) := by
  have q := cell hd hl (fun _ => (1:ℝ))
  simp only [cellVolume,setIntegral_const,smul_eq_mul,mul_one] at q
  have t : cellSize (boxBasis (mul_pos hl hd)) = (L^2)⁻¹ ^2 * cellSize (boxBasis hd) := by
    rw [inv_pow,←pow_mul]; exact q
  rw [normalizedWave,normalizedWave,t,sqrt_mul (by positivity),sqrt_sq (by positivity),
    boxMomentum,←smul_smul,phase_scale,boxMomentum]
  push_cast
  simp [inv_inv,mul_assoc,mul_left_comm]

def physicalBlock (hd : 0<d) (σ e : ℝ) (A : V → V) (l k : TorusMode) : DiracMatrix :=
  let b := boxBasis hd
  fun i j => ∫ x, conj (normalizedWave b (boxMomentum d l) x)*
    (∫ y,relativeChordEndpoint b σ e A x y (i,j)*normalizedWave b (boxMomentum d k) y ∂cellVolume b)
      ∂cellVolume b

theorem width (hd : 0<d) (hl : 0<L) (hs : σ∈Ioc (0:ℝ) 1) (e m : ℝ)
    {A : V → V} (hA : Continuous A) (l k : TorusMode) :
    let h : Continuous (rescale L A) := by unfold rescale; fun_prop
    relativeFourierBlock (mul_pos hl hd) hs e h l k * freeDiracPropagator (L*m) (boxMomentum (L*d) k) =
    physicalBlock hd (L*σ) e A l k * freeDiracPropagator m (boxMomentum d k) := by
  intro h
  have mom (r) : boxMomentum (L*d) r = L • boxMomentum d r := by rw [boxMomentum,←smul_smul]; rfl
  suffices eq : relativeFourierBlock (mul_pos hl hd) hs e h l k =
      (L:ℂ) • physicalBlock hd (L*σ) e A l k by
    rw [eq,mom,propagator hl,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hl.ne'),one_smul]
  ext i j
  rw [relative_chord_fourier_entry,Matrix.smul_apply,smul_eq_mul,physicalBlock]
  let b := boxBasis hd
  let F := fun x : V => conj (normalizedWave b (boxMomentum d l) x)*
    (∫ y,relativeChordEndpoint b (L*σ) e A x y (i,j)*normalizedWave b (boxMomentum d k) y ∂cellVolume b)
  calc
    _ = (L:ℂ)^5 * (∫ x,F (L • x) ∂cellVolume (boxBasis (mul_pos hl hd))) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      unfold F b
      rw [relative_chord_unfolded_column _ hs.1 e h,relative_chord_unfolded_column hd (mul_pos hl hs.1) e hA,
          wave hd hl,wave hd hl]
      simp only [mom,lifted_scale hl hs.1,map_mul,map_pow,Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [cell hd hl,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,←mul_assoc]
      change _ = (L:ℂ)*(∫ x,F x ∂cellVolume b)
      congr 1
      field_simp

end ChordUnits
end UV.RelativeSoft
