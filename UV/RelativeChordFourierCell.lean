import UV.RelativeChordGreen
import UV.RelativeChordFrame
import UV.ContinueWilsonKernelOperator

/-! Normalized Fourier waves on the *position* period cell. The four
coordinates refer to the orthonormal chart of the locked Euclidean plane. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Set Real UV.HeatLinkMarks UV.FurtherCurvatureShell
open scoped RealInnerProductSpace Pointwise ComplexConjugate

def cellSize (b : NormalReciprocalBasis) := volume.real (ZSpan.fundamentalDomain b)

theorem cellSize_pos (b : NormalReciprocalBasis) : 0 < cellSize b :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b) (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne

def boxMomentum (d : ℝ) (k : TorusMode) := d • ChargedDirichlet.modeVector k

def boxBasis {d : ℝ} (hd : 0<d) : NormalReciprocalBasis :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.isUnitSMul
    (w := fun _ => 2*π/d) (fun _ => (div_pos (by positivity) hd).ne'.isUnit)

private theorem wave_add (q x y : OSFourSpace) : phase q (x+y) = phase q x*phase q y := by
  simp [phase,inner_add_left,add_mul,Complex.exp_add]

/-- The original scalar spacing is the cubic specialization. -/
def cube {d : ℝ} (hd : 0<d) : ChordFrame where
  basis := boxBasis hd
  map := d • ContinuousLinearMap.id ℝ OSFourSpace
  pair := by
    intro i x
    simp [boxBasis,Module.Basis.isUnitSMul_apply,EuclideanSpace.inner_single_left,
      real_inner_smul_left,real_inner_smul_right]
    field_simp

theorem ChordFrame.character (hd : ChordFrame) (k : TorusMode) (w : NormalReciprocalLattice (hd.basis)) :
    phase (hd.mom k) w=1 := by
  have pair (x : OSFourSpace) (hx : x ∈ NormalReciprocalLattice (hd.basis)) :
      ∃ n : ℤ, ⟪x,hd.mom k⟫ = (n:ℝ)*(2*π) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      refine ⟨k i,?_⟩
      rw [ChordFrame.mom,hd.pair,mul_comm]
      rfl
    | zero => exact ⟨0,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨n,hn⟩ := ha; obtain ⟨j,hj⟩ := hb
      exact ⟨n+j,by rw [inner_add_left,hn,hj,Int.cast_add,add_mul]⟩
    | smul a x _ h =>
      obtain ⟨n,hn⟩ := h
      refine ⟨a*n,?_⟩
      rw [←Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left,hn,Int.cast_mul,mul_assoc]
  obtain ⟨n,hn⟩ := pair w w.property
  simp only [phase,hn,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_ofNat]
  simpa only [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I n

theorem box_character_dual {d : ℝ} (hd : 0<d) (k : TorusMode) (w : NormalReciprocalLattice (boxBasis hd)) :
    phase (boxMomentum d k) w=1 := (cube hd).character k w

theorem periodic_cell_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : NormalReciprocalBasis) (f : OSFourSpace → F)
    (period : ∀ w : NormalReciprocalLattice b, ∀ x, f ((w:OSFourSpace)+x)=f x) (a : OSFourSpace) :
    (∫ x, f (x+a) ∂cellVolume b) = ∫ x,f x ∂cellVolume b := by
  let L := NormalReciprocalLattice b
  letI : MeasurableVAdd L OSFourSpace := inferInstanceAs (MeasurableVAdd (NormalReciprocalLattice b).toAddSubgroup OSFourSpace)
  letI : VAddInvariantMeasure L OSFourSpace volume := inferInstanceAs (VAddInvariantMeasure (NormalReciprocalLattice b).toAddSubgroup OSFourSpace volume)
  let S := ZSpan.fundamentalDomain b
  let e := MeasurableEquiv.addRight a
  have mp := measurePreserving_add_right volume a
  have fd := ZSpan.isAddFundamentalDomain b volume
  have shift := fd.image_of_equiv e.toEquiv (measurePreserving_sub_right volume a).quasiMeasurePreserving
    (Equiv.refl L) (fun w x => by change (w:OSFourSpace)+x+a=w+(x+a); abel)
  exact (mp.setIntegral_image_emb e.measurableEmbedding f S).symm.trans (shift.setIntegral_eq fd period)

private theorem integral_nonzero_character (b : NormalReciprocalBasis) {q : OSFourSpace} (hq : q≠0)
    (dual : ∀ w : NormalReciprocalLattice b, phase q w=1) : (∫ x,phase q x ∂cellVolume b)=0 := by
  let a := (π/‖q‖^2) • q
  have sign : phase q a = -1 := by
    have ht : ⟪a,q⟫=π := by rw [real_inner_smul_left,real_inner_self_eq_norm_sq]; exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq))
    simpa only [phase,ht] using Complex.exp_pi_mul_I
  have h := periodic_cell_translate b (phase q) (fun w x => by rw [wave_add,dual,one_mul]) a
  simp_rw [wave_add q _ a,sign,mul_neg_one,integral_neg] at h
  linear_combination -h/2

def normalizedWave (b : NormalReciprocalBasis) (q x : OSFourSpace) : ℂ :=
  ((sqrt (cellSize b))⁻¹ : ℝ) * phase q x

private theorem wave_mem (b : NormalReciprocalBasis) (q : OSFourSpace) :
    MemLp (normalizedWave b q) 2 (cellVolume b) := by
  refine MemLp.of_bound (by unfold normalizedWave phase; fun_prop) ((sqrt (cellSize b))⁻¹) (ae_of_all _ fun x => ?_)
  simp [normalizedWave,phase_norm,abs_of_pos (sqrt_pos.mpr (cellSize_pos b))]

def cellMode (b : NormalReciprocalBasis) (q : OSFourSpace) : Lp ℂ 2 (cellVolume b) :=
  (wave_mem b q).toLp _

theorem cellMode_coe (b : NormalReciprocalBasis) (q : OSFourSpace) :
    (cellMode b q : OSFourSpace → ℂ) =ᵐ[cellVolume b] normalizedWave b q :=
  (wave_mem b q).coeFn_toLp

private theorem wave_pair (q s x : OSFourSpace) : phase s x * conj (phase q x) = phase (s-q) x := by
  unfold phase; rw [inner_sub_right,Complex.ofReal_sub,sub_mul,←Complex.exp_conj,←Complex.exp_add]; simp [sub_eq_add_neg]

/-- Each reciprocal mode, including zero,
has unit L² norm with respect to ordinary cell volume. -/
theorem relative_chord_box_orthonormal (hd : ChordFrame) :
    Orthonormal ℂ (fun k : TorusMode => cellMode (hd.basis) (hd.mom k)) := by
  classical
  let b := hd.basis
  let q := hd.mom
  have hv := cellSize_pos b
  apply orthonormal_iff_ite.mpr
  intro k l
  rw [L2.inner_def]
  have hpt : (fun x => inner ℂ (cellMode b (q k) x) (cellMode b (q l) x)) =ᵐ[cellVolume b]
      fun x => ((cellSize b)⁻¹:ℝ) * phase (q l-q k) x := by
    filter_upwards [cellMode_coe b (q k),cellMode_coe b (q l)] with x hk hl
    rw [hk,hl,RCLike.inner_apply,normalizedWave,normalizedWave,map_mul,Complex.conj_ofReal,←wave_pair]
    have e : ((sqrt (cellSize b))⁻¹:ℝ)*((sqrt (cellSize b))⁻¹:ℝ)=(cellSize b)⁻¹ := by rw [←mul_inv,←sq,sq_sqrt hv.le]
    rw [←e,Complex.ofReal_mul]; ring
  rw [integral_congr_ae hpt,integral_const_mul]
  by_cases eqn : k=l
  · subst l
    simp [phase,cellVolume,cellSize,measureReal_def,b,q,Complex.real_smul]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hv.ne')
  · have hne : q l-q k ≠ 0 := by
      intro h
      exact eqn (hd.mom_inj (sub_eq_zero.mp h)).symm
    have dual (w : NormalReciprocalLattice b) : phase (q l-q k) w=1 := by
      rw [←wave_pair,hd.character l,hd.character k]; simp
    rw [integral_nonzero_character b hne dual, mul_zero,if_neg eqn]

end UV.RelativeSoft
