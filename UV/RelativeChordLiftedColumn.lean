import UV.RelativeChordFourierBlocks
import UV.HeatLinkSpinTransform

/-! The incoming Fourier wave unfolds on the universal cover at the
actual starting point of the Wilson chord. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Set Real UV.HeatLinkMarks UV.FurtherCurvatureShell
open scoped ENNReal RealInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
open private wave_add from UV.RelativeChordFourierCell

private theorem phase_entry_integrable {σ : ℝ} (hσ : 0<σ) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (x q : OSFourSpace) (i j : Fin 4) :
    Integrable (fun z => phase q z*liftedEntry σ e A x z i j) := by
  apply (relative_chord_lift_mass hσ).1.mono'
  · apply Continuous.aestronglyMeasurable
    apply (by unfold phase; fun_prop : Continuous (phase q)).mul
    apply ((chord_continuous e hA).comp (continuous_const.prodMk continuous_id)).mul
    simp only [spinKernel,diracSlash, Matrix.smul_apply, Matrix.sum_apply]
    unfold density wilsonHeatWindow; fun_prop
  · exact ae_of_all _ fun z => by rw [norm_mul,phase_norm,one_mul]; exact lift_entry_le hσ ..

private theorem unfold_wave (hd : ChordFrame) (x : OSFourSpace) (k : TorusMode)
    (F : OSFourSpace → ℂ) (hi : Integrable (fun z => phase (hd.mom k) z*F z)) :
    let b := hd.basis
    let q := hd.mom k
    (∫ y,normalizedWave b q y*(∑' w : NormalReciprocalLattice b,F ((w:OSFourSpace)+(y-x))) ∂cellVolume b) =
      normalizedWave b q x * ∫ z,phase q z*F z := by
  intro b q
  let L := NormalReciprocalLattice b
  letI : MeasurableVAdd L OSFourSpace := inferInstanceAs (MeasurableVAdd (NormalReciprocalLattice b).toAddSubgroup OSFourSpace)
  letI : VAddInvariantMeasure L OSFourSpace volume := inferInstanceAs (VAddInvariantMeasure (NormalReciprocalLattice b).toAddSubgroup OSFourSpace volume)
  let f := fun z => phase q z*F z
  let g := fun y => f (y-x)
  have gi : Integrable g := hi.comp_sub_right x
  have eqn (w : L) (y : OSFourSpace) :
      normalizedWave b q x*g ((w:OSFourSpace)+y) =
        normalizedWave b q y*F ((w:OSFourSpace)+(y-x)) := by
    simp only [g,f,add_sub_assoc,wave_add,show phase q w=1 from hd.character k w,one_mul,normalizedWave]
    rw [←mul_assoc, mul_assoc (((sqrt (cellSize b))⁻¹:ℝ):ℂ),←wave_add,add_sub_cancel]
  let cell := ZSpan.isAddFundamentalDomain b volume
  have tot := cell.lintegral_eq_tsum'' (fun y => ‖g y‖ₑ)
  have fin : (∑' w : L,∫⁻ y in ZSpan.fundamentalDomain b,‖g ((w:OSFourSpace)+y)‖ₑ)≠⊤ :=
    (show _ = ∫⁻ y,‖g y‖ₑ from tot.symm) ▸ gi.2.ne
  have id y : normalizedWave b q y*(∑' w : L,F ((w:OSFourSpace)+(y-x))) =
      normalizedWave b q x*∑' w : L,g ((w:OSFourSpace)+y) := by
    rw [←tsum_mul_left,←tsum_mul_left]
    exact tsum_congr (fun w => (eqn w y).symm)
  rw [integral_congr_ae (ae_of_all (cellVolume b) id),integral_const_mul]
  congr 1
  change (∫ y in ZSpan.fundamentalDomain b, ∑' w : L, g ((w:OSFourSpace)+y))=_
  rw [integral_tsum (fun w : L => (gi.comp_add_left (w:OSFourSpace)).aestronglyMeasurable.restrict) fin]
  exact (cell.integral_eq_tsum'' g gi).symm.trans (integral_sub_right_eq_self f x)

/-- At every starting point the actual relative endpoint applied to a
normalized incoming wave is a single Euclidean integral, retaining both
the Wilson phase and the subtracted free endpoint. -/
theorem relative_chord_unfolded_column {σ : ℝ} (hd : ChordFrame) (hs : 0<σ) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (x : OSFourSpace) (k : TorusMode) (i j : Fin 4) :
    let b := hd.basis
    let q := hd.mom k
    (∫ y,relativeChordEndpoint b σ e A x y (i,j)*normalizedWave b q y ∂cellVolume b) =
      normalizedWave b q x*((∫ z,phase q z*liftedEntry σ e A x z i j)-
        ∫ z,phase q z*liftedEntry σ 0 A x z i j) := by
  intro b q
  let u := fun a z => liftedEntry σ a A x z i j
  let F := fun z => u e z-u 0 z
  have hi a := phase_entry_integrable hs a hA x q i j
  have id z : phase q z * F z = phase q z*u e z-phase q z*u 0 z := mul_sub ..
  have hf : Integrable (fun z => phase q z*F z) := by simp_rw [id]; exact (hi e).sub (hi 0)
  have entry y : relativeChordEndpoint b σ e A x y (i,j) =
      ∑' w : NormalReciprocalLattice b,F ((w:OSFourSpace)+(y-x)) :=
    ((endpoint_entry_limit b hs e A x y i j).sub (endpoint_entry_limit b hs 0 A x y i j)).tsum_eq.symm
  simp_rw [entry,mul_comm _ (normalizedWave b q _)]
  rw [unfold_wave hd x k F hf]
  congr 1
  exact (integral_congr_ae (ae_of_all volume id)).trans (integral_sub (hi e) (hi 0))

private def spinEntryMap (i j : Fin 4) : DiracMatrix →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun M => by simpa using wilson_matrix_entry_le_opnorm M i j)

private theorem kinetic_entry {σ : ℝ} (hs : 0<σ) (q : OSFourSpace) (i j : Fin 4) :
    (∫ z, phase q z*spinKernel σ z i j)=kinetic σ q i j := by
  let f := fun z => phase q z • spinKernel σ z
  have hi : Integrable f := by
    apply (spin_moment hs 0).mono'
    · apply Continuous.aestronglyMeasurable
      unfold f spinKernel density wilsonHeatWindow phase diracSlash
      fun_prop
    · exact ae_of_all _ fun z => by simp [f,norm_smul,phase_norm]
  have he := (spinEntryMap i j).integral_comp_comm hi
  exact he.trans (congrArg (fun M : DiracMatrix => M i j) (spin_transform hs q))

private theorem constant_transform {σ : ℝ} (hs : 0<σ) (e : ℝ) (a q x : OSFourSpace) (i j : Fin 4) :
    (∫ z, phase q z*liftedEntry σ e (fun _ => a) x z i j) = kinetic σ (q+e • a) i j := by
  rw [←kinetic_entry hs]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [liftedEntry,chordPhase,intervalIntegral.integral_const,sub_zero,one_smul,
      phase,inner_add_right,real_inner_smul_right,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]

/-- Double position-cell integral against the normalized Fourier waves for
a constant external connection at any positive width. -/
def constantCellBlock {d : ℝ} (hd : 0<d) (σ e : ℝ) (a : OSFourSpace) (l k : TorusMode) : DiracMatrix :=
  let b := (cube hd).basis
  fun i j => ∫ x, conj (normalizedWave b ((cube hd).mom l) x)*
    (∫ y,relativeChordEndpoint b σ e (fun _ => a) x y (i,j)*normalizedWave b ((cube hd).mom k) y ∂cellVolume b) ∂cellVolume b

/-- A spatially constant real connection gives a shifted kinetic symbol at
every reciprocal momentum. Orthogonality eliminates all off-diagonal blocks. -/
theorem relative_chord_constant_cell_symbol {d σ : ℝ} (hd : 0<d) (hs : 0<σ)
    (e : ℝ) (a : OSFourSpace) (l k : TorusMode) :
    constantCellBlock hd σ e a l k =
      if l=k then kinetic σ (boxMomentum d k+e • a)-kinetic σ (boxMomentum d k) else 0 := by
  classical
  let b := (cube hd).basis
  let q := (cube hd).mom
  ext i j
  unfold constantCellBlock
  simp_rw [relative_chord_unfolded_column (cube hd) hs e (continuous_const (y:=a)),
    constant_transform hs,zero_smul,add_zero,←mul_assoc,integral_mul_const]
  have he := orthonormal_iff_ite.mp (relative_chord_box_orthonormal (cube hd)) l k
  rw [L2.inner_def] at he
  have eqn : (∫ x,conj (normalizedWave b (q l) x)*normalizedWave b (q k) x ∂cellVolume b) =
      if l=k then 1 else 0 := by
    refine (integral_congr_ae ?_).trans he
    filter_upwards [cellMode_coe b (q l),cellMode_coe b (q k)] with x hl hk
    rw [hl,hk,RCLike.inner_apply,mul_comm]
  rw [eqn]
  split <;> simp
  rfl

/-- In the range of the general square-kernel construction, its
operator coefficients agree with the double-integral realization. -/
theorem relative_chord_constant_cell_agrees {d σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1)
    (e : ℝ) (a : OSFourSpace) (l k : TorusMode) :
    relativeFourierBlock (cube hd) hs e (continuous_const (y:=a)) l k=constantCellBlock hd σ e a l k := by
  ext i j; exact relative_chord_fourier_entry (cube hd) hs e continuous_const l k i j

/-- A spatially constant real connection gives a shifted kinetic symbol at
every reciprocal momentum. Orthogonality eliminates all off-diagonal blocks. -/
theorem relative_chord_constant_block {d σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1)
    (e : ℝ) (a : OSFourSpace) (l k : TorusMode) :
    relativeFourierBlock (cube hd) hs e (continuous_const (y:=a)) l k =
      if l=k then kinetic σ (boxMomentum d k+e • a)-kinetic σ (boxMomentum d k) else 0 := by
  rw [relative_chord_constant_cell_agrees,relative_chord_constant_cell_symbol hd hs.1]

end UV.RelativeSoft
