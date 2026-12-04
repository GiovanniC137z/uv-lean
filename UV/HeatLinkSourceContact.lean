import UV.HeatLinkSpinTransform
import UV.HeatLinkRoutedWords
import UV.HeatLinkPeriodicGauge

/-! Fourier coefficients of the straight Wilson chord in the charged action.
The outgoing momentum labels the massive inverse. Reversing each chord
fraction explains the negative photon transfers in the vertex on that leg. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks

private instance : MeasurableSpace DiracMatrix := borel _
private instance : BorelSpace DiracMatrix := ⟨rfl⟩

theorem plane_character_add (k l z : OSFourSpace) : phase (k+l) z=phase k z*phase l z := by
  simp only [phase,inner_add_right,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem plane_character_add_position (k x z : OSFourSpace) : phase k (x+z)=phase k x*phase k z := by
  simp only [phase,inner_add_left,Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem plane_character_sum {n : ℕ} (p : Fin n → OSFourSpace) (z : OSFourSpace) :
    phase (∑ i,p i) z=∏ i,phase (p i) z := by
  simp only [phase,inner_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

/-- One Fourier mode in the first variation of the straight Wilson phase. -/
def chordLeg (u : UnitVector OSFourSpace) (p x z : OSFourSpace) :=
  (Complex.I*(⟪z,u.val⟫:ℝ)) * ∫ t in (0:ℝ)..1, phase p (x+t • z)

private theorem reverse_wave (p z : OSFourSpace) :
    (∫ t in (0:ℝ)..1,phase p (t • z)) =
    phase p z * ∫ t in (0:ℝ)..1,phase (t • (-p)) z := by
  rw [←intervalIntegral.integral_const_mul]
  have rev := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) (fun t => phase p (t • z)) 1
  simp only [sub_self,sub_zero] at rev
  rw [←rev]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  simp only [phase,←Complex.exp_add]
  congr 1
  simp only [real_inner_smul_left,real_inner_smul_right,inner_neg_right,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem chordLeg_read (u : UnitVector OSFourSpace) (p x z : OSFourSpace) :
    chordLeg u p x z = (phase p x*phase p z) *
      ∫ t, (Complex.I*(⟪z,u.val⟫:ℝ))*phase (t • (-p)) z ∂volume.restrict (Icc (0:ℝ) 1) := by
  unfold chordLeg
  simp_rw [plane_character_add_position]
  rw [intervalIntegral.integral_const_mul,reverse_wave,intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioc_ae_eq_Icc, integral_const_mul]
  ring

private theorem spin_cont (σ : ℝ) : Continuous (spinKernel σ) := by
  have hd : Continuous (density σ) := by unfold density wilsonHeatWindow; fun_prop
  have hs : Continuous diracSlash := by
    unfold diracSlash
    exact continuous_finset_sum _ fun j _ =>
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous).smul continuous_const
  exact (hd.div_const _).smul hs

/-- The marked charged vertex of the manuscript, before periodic Fourier
projection. All insertions on a common displacement have independent
straight-chord fractions and keep their original unit polarizations. -/
theorem straight_chord_fourier {n : ℕ} {σ : ℝ} (hσ : 0<σ)
    (u : Fin n→UnitVector OSFourSpace) (p : Fin n→OSFourSpace) (incoming x : OSFourSpace) :
    let out := incoming+∑ i,p i
    (∫ z, (phase incoming (x+z) * ∏ i,chordLeg (u i) (p i) x z) • spinKernel σ z) =
      phase out x • contactAverage (twoBandPathFractions n) σ u (chordShift 0 (fun i => -p i)) out := by
  intro out
  let fraction := (volume : Measure ℝ).restrict (Icc 0 1)
  let A := fun i (t : ℝ) z => (Complex.I * (⟪z,(u i).val⟫:ℝ)) * phase (t • (-p i)) z
  let F := fun (z : OSFourSpace) (t : Fin n→ℝ) => (phase out z * ∏ i,A i (t i) z) • spinKernel σ z
  have cp : Continuous (fun s : OSFourSpace × (Fin n→ℝ) => F s.1 s.2) := by
    unfold F A phase
    exact (by fun_prop : Continuous (fun s : OSFourSpace × (Fin n→ℝ) =>
      Complex.exp ((⟪s.1,out⟫:ℝ)*Complex.I) *
        ∏ i,(Complex.I*(⟪s.1,(u i).val⟫:ℝ))*Complex.exp ((⟪s.1,s.2 i • (-p i)⟫:ℝ)*Complex.I))).smul
      ((spin_cont σ).comp continuous_fst)
  have fi : Integrable (fun s : OSFourSpace × (Fin n→ℝ) => F s.1 s.2) (volume.prod (twoBandPathFractions n)) := by
    refine ((spin_moment hσ n).comp_fst (ν:=twoBandPathFractions n)).mono' cp.measurable.aestronglyMeasurable ?_
    apply ae_of_all
    intro s
    simp only [F,A,norm_smul,norm_mul,norm_prod,phase_norm,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,one_mul,mul_one]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ ∏ _ : Fin n, ‖s.1‖ := Finset.prod_le_prod (fun i _ => abs_nonneg ⟪s.1,(u i).val⟫)
        (fun i _ => (abs_real_inner_le_norm s.1 (u i).val).trans_eq (by rw [(u i).property,mul_one]))
      _ = _ := by simp
  have left (z : OSFourSpace) :
      (phase incoming (x+z) * ∏ i,chordLeg (u i) (p i) x z) • spinKernel σ z =
        phase out x • (∫ t,F z t ∂twoBandPathFractions n) := by
    simp_rw [chordLeg_read]
    simp only [Finset.prod_mul_distrib,plane_character_add_position]
    dsimp only [F]
    have cube : (∫ a : Fin n→ℝ, ∏ i,A i (a i) z ∂twoBandPathFractions n) =
        ∏ i,∫ t,A i t z ∂fraction := integral_fintype_prod_eq_prod (μ:=fun _ : Fin n => fraction) (fun i t => A i t z)
    rw [integral_smul_const,integral_const_mul,cube]
    simp only [out,plane_character_add,plane_character_sum,smul_smul]
    congr 1
    dsimp only [A,fraction]
    ring
  have right (t : Fin n→ℝ) : (∫ z,F z t) = mark σ u (out+chordShift 0 (fun i => -p i) t) := by
    rw [spin_mark_transform hσ]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    simp only [F,A,chordShift,zero_add,plane_character_add,plane_character_sum,Finset.prod_mul_distrib,smul_smul]
    congr 1
    ring
  simp_rw [left]
  rw [integral_smul,integral_integral_swap fi]
  simp_rw [right]
  rfl

end UV.HeatLinkMarks
