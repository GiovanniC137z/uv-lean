import UV.HeatLinkPhaseLower
import UV.ContinueNormalFrequency

/-! The periodized straight Wilson spin kernel in two endpoint
coordinates. Reversing an image reverses its oriented Wilson chord. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane
open scoped ENNReal RealInnerProductSpace ComplexConjugate
namespace UV.HeatLinkMarks

def LatticePeriodic (b : NormalReciprocalBasis) (A : OSFourSpace → OSFourSpace) : Prop :=
  ∀ (w : NormalReciprocalLattice b) x, A ((w:OSFourSpace)+x)=A x

theorem reverse_chord {b : NormalReciprocalBasis} {A : OSFourSpace → OSFourSpace} (hA : LatticePeriodic b A)
    (e : ℝ) (w : NormalReciprocalLattice b) (x y : OSFourSpace) :
    let v := (w:OSFourSpace)+(y-x)
    conj (chordPhase e A y (-v)) = chordPhase e A x v := by
  intro v
  let f := fun t : ℝ => ⟪v,A (x+t • v)⟫
  have he (t : ℝ) : (w:OSFourSpace)+(y+t • (-v))=x+(1-t) • v := by
    rw [sub_smul,one_smul,smul_neg]; dsimp only [v]; abel
  have hg (t : ℝ) : ⟪-v,A (y+t • (-v))⟫ = -f (1-t) := by rw [←hA w (y+t • (-v)),he,inner_neg_left]
  have hi : (∫ t in (0:ℝ)..1, ⟪-v,A (y+t • (-v))⟫) = -(∫ t in (0:ℝ)..1, f t) := by
    simp_rw [hg]
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left]; norm_num
  unfold chordPhase
  rw [hi,←Complex.exp_conj]
  congr 1; simp [f]

theorem envelope_period (b : NormalReciprocalBasis) (σ : ℝ) (w : NormalReciprocalLattice b) (x : OSFourSpace) :
    liftEnvelope b σ ((w:OSFourSpace)+x)=liftEnvelope b σ x := by
  have h := (Equiv.addRight w).tsum_eq (fun k : NormalReciprocalLattice b => ENNReal.ofReal (liftSize σ ((k:OSFourSpace)+x)))
  apply Eq.trans _ h
  apply tsum_congr; intro k
  change ENNReal.ofReal (liftSize σ ((k:OSFourSpace)+(w+x))) = ENNReal.ofReal (liftSize σ (((k+w:NormalReciprocalLattice b):OSFourSpace)+x))
  rw [Submodule.coe_add,add_assoc]

theorem shifted_cell_square (b : NormalReciprocalBasis) (σ : ℝ) (x : OSFourSpace) :
    (∫⁻ y in ZSpan.fundamentalDomain b, (liftEnvelope b σ (y-x))^2) =
      ∫⁻ z in ZSpan.fundamentalDomain b, (liftEnvelope b σ z)^2 := by
  let S := ZSpan.fundamentalDomain b
  let L := NormalReciprocalLattice b
  let g := fun z => ENNReal.ofReal (liftSize σ z)*liftEnvelope b σ z
  have hl : Measurable (liftSize σ) := by unfold liftSize density wilsonHeatWindow; fun_prop
  have hg : Measurable g := hl.ennreal_ofReal.mul (Measurable.ennreal_tsum (fun k : L =>
    (hl.comp (measurable_const.add measurable_id)).ennreal_ofReal))
  have h (z : OSFourSpace) : (liftEnvelope b σ z)^2=∑' k : L, g ((k:OSFourSpace)+z) := by
    dsimp only [g]; simp_rw [envelope_period]
    rw [ENNReal.tsum_mul_right,pow_two]; rfl
  have he (d : OSFourSpace) : (∫⁻ y in S,(liftEnvelope b σ (y+d))^2)=∫⁻ z, g z := by
    simp_rw [h,←add_assoc]
    rw [lintegral_tsum (f := fun (k : L) (z : OSFourSpace) => g (((k:OSFourSpace)+z)+d)) (fun k =>
      (hg.comp ((measurable_const.add measurable_id).add_const d)).aemeasurable)]
    letI : MeasurableVAdd L OSFourSpace := inferInstanceAs (MeasurableVAdd (NormalReciprocalLattice b).toAddSubgroup OSFourSpace)
    letI : VAddInvariantMeasure L OSFourSpace volume := inferInstanceAs (VAddInvariantMeasure (NormalReciprocalLattice b).toAddSubgroup OSFourSpace volume)
    exact ((ZSpan.isAddFundamentalDomain b volume).lintegral_eq_tsum'' (fun z => g (z+d))).symm.trans (lintegral_add_right_eq_self _ d)
  simpa only [sub_eq_add_neg,add_zero] using (he (-x)).trans (he 0).symm

def endpointSpin (b : NormalReciprocalBasis) (σ e : ℝ) (A : OSFourSpace → OSFourSpace) (x y : OSFourSpace) :=
  phasedSpin (b := b) σ (fun k z => chordPhase e A x ((k:OSFourSpace)+z)) (y-x)

theorem endpoint_hs_upper (b : NormalReciprocalBasis) :
    ∃ C c : ℝ, 0≤C ∧ 0<c ∧ ∀ σ : ℝ, 0<σ → σ≤1 → ∀ (e : ℝ) (A : OSFourSpace → OSFourSpace),
      (∫⁻ x in ZSpan.fundamentalDomain b, ∫⁻ y in ZSpan.fundamentalDomain b,
        ‖endpointSpin b σ e A x y‖ₑ^2) ≤
      volume (ZSpan.fundamentalDomain b)*ENNReal.ofReal (liftDiagonal σ*(1+C*exp (-c/σ^2))) := by
  obtain ⟨C,c,hC,hc,H⟩ := full_lift_upper b
  refine ⟨C,c,hC,hc,fun σ hσ h₁ e A => ?_⟩
  let S := ZSpan.fundamentalDomain b
  have h (x : OSFourSpace) := (lintegral_mono (μ := volume.restrict S) (fun y =>
    pow_le_pow_left' (phased_spin_le (b := b) hσ (fun k z => chordPhase e A x ((k:OSFourSpace)+z))
      (fun _ _ => chordPhase_norm ..) (y-x)) 2)).trans ((shifted_cell_square b σ x).le.trans (H σ hσ h₁))
  apply (lintegral_mono h).trans_eq; simp [mul_comm]

def liftedEntry (σ e : ℝ) (A : OSFourSpace → OSFourSpace) (x v : OSFourSpace) (i j : Fin 4) :=
  chordPhase e A x v * spinKernel σ v i j

theorem entry_sum (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ) (e : ℝ) (A : OSFourSpace → OSFourSpace)
    (x y : OSFourSpace) (i j : Fin 4) :
    endpointSpin b σ e A x y (i,j)=∑' w : NormalReciprocalLattice b, liftedEntry σ e A x ((w:OSFourSpace)+(y-x)) i j := by
  let v := fun w : NormalReciprocalLattice b => (w:OSFourSpace)+(y-x)
  let f := fun w : NormalReciprocalLattice b => chordPhase e A x (v w) • spinHS σ (v w)
  have h : Summable f := by
    apply Summable.of_norm
    simpa only [f,norm_smul,chordPhase_norm,one_mul,spinHS_norm hσ] using lift_sum b hσ (y-x)
  exact ((EuclideanSpace.proj (𝕜 := ℂ) (i,j)).map_tsum h)

theorem spinKernel_negative_adjoint (σ : ℝ) (v : OSFourSpace) :
    spinKernel σ (-v) = -(spinKernel σ v).conjTranspose := by
  have hd : density σ (-v)=density σ v := by simp only [density_eq,norm_neg]
  rw [spinKernel,spinKernel,hd,Matrix.conjTranspose_smul,UV.FurtherOptical.slash_adjoint,
    show diracSlash (-v)= -diracSlash v by rw [←neg_one_smul ℝ v,diracSlash_real_smul]; simp]
  simp

theorem endpoint_skew {b : NormalReciprocalBasis} {A : OSFourSpace → OSFourSpace} (hA : LatticePeriodic b A)
    {σ : ℝ} (hσ : 0<σ) (e : ℝ) (x y : OSFourSpace) (i j : Fin 4) :
    conj (endpointSpin b σ e A y x (j,i))= -endpointSpin b σ e A x y (i,j) := by
  rw [entry_sum b hσ,entry_sum b hσ,Complex.conj_tsum,←tsum_neg]
  rw [←(Equiv.neg (NormalReciprocalLattice b)).tsum_eq (f := fun w : NormalReciprocalLattice b =>
    conj (liftedEntry σ e A y ((w:OSFourSpace)+(x-y)) j i))]
  apply tsum_congr; intro w
  let v := (w:OSFourSpace)+(y-x)
  have hv : (((Equiv.neg (NormalReciprocalLattice b)) w:NormalReciprocalLattice b):OSFourSpace)+(x-y) = -v := by
    change (-(w:OSFourSpace))+(x-y) = -((w:OSFourSpace)+(y-x)); abel
  rw [hv,liftedEntry,liftedEntry,map_mul,reverse_chord hA e w x y,spinKernel_negative_adjoint]
  simp only [Matrix.neg_apply,Matrix.conjTranspose_apply,map_neg,starRingEnd_apply,star_star,mul_neg]; rfl

end UV.HeatLinkMarks
