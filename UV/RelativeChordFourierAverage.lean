import UV.RelativeChordFourierSections

/-! A Fourier weight which is a positive position-space averaging law
preserves the ordinary trace estimate for the actual finite compression. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Set Real UV.HeatLinkMarks UV.FurtherCurvatureShell
open scoped ENNReal ComplexConjugate Matrix.Norms.L2Operator
open private wave_add from UV.RelativeChordFourierCell
open private torus_period from UV.RelativeChordTorus
open private torus_green_measurable lift_even from UV.RelativeChordPairing
open private phase_slice_meas from UV.RelativeChordGreen
open private endpoint_envelope from UV.RelativeChordEndpoint
local instance : MeasurableSpace DiracMatrix := borel _
local instance : BorelSpace DiracMatrix := ⟨rfl⟩

private theorem shifted_green_integrable (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) (z : OSFourSpace) :
    Integrable (fun t => diracTorusKernel b m (t+z)) (cellVolume b) := by
  let L := NormalReciprocalLattice b
  letI : MeasurableVAdd L OSFourSpace := inferInstanceAs (MeasurableVAdd (NormalReciprocalLattice b).toAddSubgroup OSFourSpace)
  letI : VAddInvariantMeasure L OSFourSpace volume := inferInstanceAs (VAddInvariantMeasure (NormalReciprocalLattice b).toAddSubgroup OSFourSpace volume)
  have mg : Measurable (diracGreenLift m) := by
    simpa [diracGreenLift,phase] using
      ((phase_slice_meas m 0).stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi 0))).measurable
  refine ⟨((torus_green_measurable b m).comp (measurable_id.add_const z)).aestronglyMeasurable,?_⟩
  change (∫⁻ t in ZSpan.fundamentalDomain b, ‖diracTorusKernel b m (t+z)‖ₑ) < ⊤
  apply (lintegral_mono (fun t => (enorm_tsum_le_tsum_enorm (f:=fun k : L => diracGreenLift m ((k:OSFourSpace)+(t+z)))))).trans_lt
  simp_rw [←add_assoc]
  rw [lintegral_tsum (f:=fun (k : L) t => ‖diracGreenLift m (((k:OSFourSpace)+t)+z)‖ₑ)
    (fun k => (mg.comp ((measurable_const.add measurable_id).add_const z)).enorm.aemeasurable)]
  have he := (ZSpan.isAddFundamentalDomain b volume).lintegral_eq_tsum'' (fun t => ‖diracGreenLift m (t+z)‖ₑ)
  change (∫⁻ t, ‖diracGreenLift m (t+z)‖ₑ) = _ at he
  exact (show _ = ∫⁻ t, ‖diracGreenLift m (t+z)‖ₑ from he.symm) ▸
    (by rw [lintegral_add_right_eq_self (μ := volume) (fun t => ‖diracGreenLift m t‖ₑ) z]; exact (relative_chord_green_integrable hm).2)

private theorem wave_shift_cancel (q z t : OSFourSpace) : phase q t = conj (phase q z)*phase q (t+z) := by
  rw [wave_add,mul_left_comm,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,phase_norm]; simp

private theorem shifted_coefficient {d m : ℝ} (hd : 0<d) (hm : 0<m) (k : TorusMode) (z : OSFourSpace) :
    let b := boxBasis hd
    let q := boxMomentum d k
    (∫ t, phase q t • diracTorusKernel b m (t+z) ∂cellVolume b) =
      conj (phase q z) • freeDiracPropagator m q := by
  intro b q
  have dual := box_character_dual hd k
  let f := fun t => phase q t • diracTorusKernel b m t
  have per (w : NormalReciprocalLattice b) (x) : f ((w:OSFourSpace)+x)=f x := by
    simp only [f,wave_add,torus_period]; rw [show phase q w=1 from dual w,one_mul]
  conv_lhs => arg 2; ext t; rw [wave_shift_cancel q z t,mul_smul]
  rw [integral_smul]
  change _ • (∫ t,f (t+z) ∂cellVolume b)=_
  rw [periodic_cell_translate b f per z,show (∫ t,f t ∂cellVolume b)=_ from relative_chord_periodic_green b hm q dual]

def sectionDensity {d : ℝ} (hd : 0<d) (S : Finset TorusMode) (w : S → ℂ) (t : OSFourSpace) : ℂ :=
  ∑ k : S, ((cellSize (boxBasis hd))⁻¹:ℝ)*w k*phase (boxMomentum d k) t

private theorem density_cont {d : ℝ} (hd : 0<d) (S : Finset TorusMode) (w : S → ℂ) :
    Continuous (sectionDensity hd S w) := by unfold sectionDensity phase; fun_prop

/-- The weighted finite free kernel is exactly a cell convolution of
the full periodic Green kernel with the Fourier polynomial of the weights. -/
theorem relative_chord_return_average {d m : ℝ} (hd : 0<d) (hm : 0<m) (S : Finset TorusMode)
    (w : S → ℂ) (x y : OSFourSpace) :
    let b := boxBasis hd
    returnSection hd m S w x y =
      ∫ t, sectionDensity hd S w t • diracTorusKernel b m (t+(x-y)) ∂cellVolume b := by
  intro b
  let z := x-y
  let c : ℂ := ((cellSize b)⁻¹:ℝ)
  let q := boxMomentum d
  let F := fun k : S => fun t => phase (q k) t • diracTorusKernel b m (t+z)
  have hi k : Integrable (F k) (cellVolume b) := by
    apply (shifted_green_integrable b hm z).norm.mono' ((by
      exact ((show Measurable (phase (q k)) by unfold phase; fun_prop).smul
        ((torus_green_measurable b m).comp (measurable_id.add_const z))).aestronglyMeasurable) : AEStronglyMeasurable (F k) _)
    exact ae_of_all _ fun t => by simp only [F,norm_smul,phase_norm,one_mul,le_refl]
  have integ k := shifted_coefficient hd hm (k:S) z
  have eqn t : sectionDensity hd S w t • diracTorusKernel b m (t+z) = ∑ k : S,(c*w k) • F k t := by
    simp only [sectionDensity,Finset.sum_smul,mul_smul,c,q,F,b]
  change _ = ∫ t,sectionDensity hd S w t • diracTorusKernel b m (t+z) ∂cellVolume b
  simp_rw [eqn]
  rw [integral_finset_sum (f := fun k t => (c*w k) • F k t) _ (fun k _ => (hi k).smul (c*w k))]
  simp_rw [integral_smul,show ∀ k, (∫ t,F k t ∂cellVolume b)=_ from integ,smul_smul]
  apply Finset.sum_congr rfl; intro k _
  have hnorm : ((sqrt (cellSize b))⁻¹:ℝ)*((sqrt (cellSize b))⁻¹:ℝ)=(cellSize b)⁻¹ := by
    rw [←mul_inv,←sq,sq_sqrt (cellSize_pos b).le]
  have hph : conj (phase (q k) z) = phase (q k) y * conj (phase (q k) x) := by
    have h := wave_shift_cancel (q k) z y
    rw [show y+z=x by dsimp [z]; abel] at h
    rw [h,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm]; simp
  congr 1
  change w k*conj (normalizedWave b (q k) x)*normalizedWave b (q k) y = c*w k*conj (phase (q k) z)
  rw [hph]; simp only [normalizedWave,map_mul,Complex.conj_ofReal,c,←hnorm,Complex.ofReal_mul]
  ring

private theorem spin_bound (Y : SpinHS) (G : DiracMatrix) :
    ‖spinContraction Y G‖ₑ ≤ 16*(‖Y‖ₑ*‖G‖ₑ) := by
  have pt (i j : Fin 4) : ‖Y (i,j)*G j i‖ₑ ≤ ‖Y‖ₑ*‖G‖ₑ := by
    rw [enorm_mul]
    apply mul_le_mul'
    · rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ _)
    · rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (wilson_matrix_entry_le_opnorm G j i)
  apply (enorm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => (enorm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => pt i j)))).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring

private theorem envelope_meas (b : NormalReciprocalBasis) (σ : ℝ) : Measurable (liftEnvelope b σ) := by
  have m : Measurable (liftSize σ) := by unfold liftSize density wilsonHeatWindow; fun_prop
  exact Measurable.ennreal_tsum (fun k : NormalReciprocalLattice b => (m.comp (measurable_const.add measurable_id)).ennreal_ofReal)

set_option maxHeartbeats 850000 in
/-- A uniform estimate for the ordinary finite trace. The bound is
multiplied only by the L¹ mass of the averaging polynomial; a probability
kernel thus has a constant independent of the finite section. -/
theorem relative_chord_averaged_trace {d m : ℝ} (hd : 0<d) (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ (hs : σ∈Ioc (0:ℝ) 1), ∀ e {A : OSFourSpace → OSFourSpace}
      (hA : Continuous A) (S : Finset TorusMode) (w : S → ℂ),
      (∫⁻ t, ‖sectionDensity hd S w t‖ₑ ∂cellVolume (boxBasis hd)) ≤ 1 →
      ‖(relativeCompression hd hs e m hA S w).trace‖ ≤ C/σ^4 := by
  let b := boxBasis hd
  let μ := cellVolume b
  obtain ⟨K,hK,H⟩ := relative_chord_shifted_pairing b hm
  refine ⟨32*cellSize b*K,by have := cellSize_pos b; positivity,?_⟩
  intro σ hs e A hA S w mass
  let B := ENNReal.ofReal (K/σ^4)
  let W := fun t => ‖sectionDensity hd S w t‖ₑ
  let G := fun z => ‖diracTorusKernel b m z‖ₑ
  let L := liftEnvelope b σ
  let f := fun (x y t : OSFourSpace) => W t*(G (t+(x-y))*L (x-y))
  have mW : Measurable W := (density_cont hd S w).measurable.enorm
  have mG : Measurable G := (torus_green_measurable b m).enorm
  have mL := envelope_meas b σ
  have row (y t : OSFourSpace) : (∫⁻ x, f x y t ∂μ) ≤ W t*B := by
    rw [show (∫⁻ x,f x y t ∂μ) = W t*(∫⁻ x,G (t+(x-y))*L (x-y) ∂μ) from
      lintegral_const_mul' _ _ (show W t ≠ ⊤ from enorm_ne_top)]
    apply mul_le_mul_left'
    simpa only [show ∀ x : OSFourSpace, x-(y-t)=t+(x-y) by intro x; abel] using H σ hs (y-t) y
  have J (y : OSFourSpace) : (∫⁻ x, ∫⁻ t, f x y t ∂μ ∂μ) ≤ B := by
    have mf : Measurable (fun p : OSFourSpace × OSFourSpace => f p.1 y p.2) :=
      (mW.comp measurable_snd).mul ((mG.comp (measurable_snd.add (measurable_fst.sub_const y))).mul
        (mL.comp (measurable_fst.sub_const y)))
    rw [lintegral_lintegral_swap (f := fun x t => f x y t) mf.aemeasurable]
    apply (lintegral_mono (row y)).trans
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_of_le_one_left' mass
  let Z := fun p : OSFourSpace × OSFourSpace => spinContraction (relativeChordEndpoint b σ e A p.1 p.2)
    (returnSection hd m S w p.1 p.2)
  have pt (x y : OSFourSpace) : ‖Z (x,y)‖ₑ ≤ 32 * ∫⁻ t,f x y t ∂μ := by
    have hy := endpoint_envelope b hs.1 e A x y
    rw [show y-x = -(x-y) by abel,lift_even] at hy
    have ret : ‖returnSection hd m S w x y‖ₑ ≤ ∫⁻ t,W t*G (t+(x-y)) ∂μ := by
      rw [relative_chord_return_average hd hm]
      exact (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun t => enorm_smul _ _)
    apply (spin_bound _ _).trans ((mul_le_mul_left' (mul_le_mul' hy ret) 16).trans_eq ?_)
    have eqn t : f x y t=(W t*G (t+(x-y)))*L (x-y) := by dsimp only [f]; ac_rfl
    simp_rw [eqn]
    have m : Measurable (fun t => W t*G (t+(x-y))) := mW.mul (mG.comp (measurable_id.add_const _))
    rw [lintegral_mul_const _ m]; dsimp only [L]; ring
  have mf : Measurable (fun p : (OSFourSpace × OSFourSpace) × OSFourSpace => f p.1.1 p.1.2 p.2) :=
    (mW.comp measurable_snd).mul ((mG.comp (measurable_snd.add (measurable_fst.fst.sub measurable_fst.snd))).mul
      (mL.comp (measurable_fst.fst.sub measurable_fst.snd)))
  apply (ENNReal.ofReal_le_ofReal_iff (by have := cellSize_pos b; positivity)).mp
  rw [ofReal_norm_eq_enorm,relative_chord_section_trace]
  change ‖∫ p,Z p ∂μ.prod μ‖ₑ ≤ _
  apply (enorm_integral_le_lintegral_enorm (μ:=μ.prod μ) Z).trans
  have cost (p : OSFourSpace × OSFourSpace) : ‖Z p‖ₑ ≤ 32 * ∫⁻ t,f p.1 p.2 t ∂μ := pt p.1 p.2
  apply (lintegral_mono (μ := μ.prod μ) cost).trans
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_prod_symm _ mf.lintegral_prod_right'.aemeasurable]
  apply (mul_le_mul_left' (lintegral_mono J) 32).trans_eq
  rw [lintegral_const,show μ univ=ENNReal.ofReal (cellSize b) by
    simp [μ,cellVolume,cellSize,measureReal_def,ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne]]
  dsimp only [B]
  rw [show (32:ℝ≥0∞)=ENNReal.ofReal (32:ℝ) by norm_num,←ENNReal.ofReal_mul (div_nonneg hK (by positivity)),
    ←ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

end UV.RelativeSoft
