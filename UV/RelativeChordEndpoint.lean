import UV.HeatLinkChiralKernel
import UV.GlobalConvergence

/-! Uniform costs of the periodized relative kernel T_b−T₀ on the actual
Wilson chord, before composing with the free resolvent. -/
noncomputable section
namespace UV.RelativeSoft
open UV.HeatLinkMarks Real MeasureTheory Set
open scoped ENNReal

def relativeChordEndpoint (b : NormalReciprocalBasis) (σ e : ℝ) (A : OSFourSpace→OSFourSpace) (x y : OSFourSpace) :=
  endpointSpin b σ e A x y-endpointSpin b σ 0 A x y

theorem relative_chord_flat_reference (b : NormalReciprocalBasis) (σ e : ℝ) (A : OSFourSpace→OSFourSpace)
    (x y : OSFourSpace) :
    relativeChordEndpoint b σ e (fun _ => 0) x y=0 ∧ relativeChordEndpoint b σ 0 A x y=0 := by
  simp [relativeChordEndpoint,endpointSpin,chordPhase]

private theorem endpoint_envelope (b : NormalReciprocalBasis) {σ : ℝ} (hs : 0<σ) (e : ℝ)
    (A : OSFourSpace→OSFourSpace) (x y : OSFourSpace) :
    ‖relativeChordEndpoint b σ e A x y‖ₑ≤2*liftEnvelope b σ (y-x) := by
  have h a : ‖endpointSpin b σ a A x y‖ₑ≤liftEnvelope b σ (y-x) :=
    phased_spin_le hs _ (fun _ _ => chordPhase_norm ..) _
  unfold relativeChordEndpoint
  rw [sub_eq_add_neg]
  apply (_root_.enorm_add_le (endpointSpin b σ e A x y) (-(endpointSpin b σ 0 A x y))).trans
  rw [enorm_neg,two_mul]
  exact add_le_add (h e) (h 0)

/-- Euclidean integral of the absolute derivative-spin lift. The factor
is independent of the field and contains exactly one inverse width. -/
theorem relative_chord_lift_mass {σ : ℝ} (hs : 0<σ) :
    Integrable (liftSize σ) ∧ (∫ z,liftSize σ z)=2*Gamma (5/2)/σ := by
  let b := (4*σ^2)⁻¹
  have hb : 0<b := by dsimp [b]; positivity
  let g := fun z : OSFourSpace => ‖z‖^((3:ℝ)-2)*exp (-b*‖z‖^2)
  let P := ((4*π*σ^2)^2*σ^2)⁻¹
  have eqn : liftSize σ=fun z => P*g z := by
    funext z
    rw [liftSize,density_eq]
    dsimp [P,g,b]
    norm_num
    ring_nf
  have hi : Integrable g := UV.massless_gaussian_integrable (by norm_num : (0:ℝ)≤3) hb
  have val : (∫ z,g z)=_ := UV.massless_gaussian_integral (by norm_num : (0:ℝ)≤3) hb
  rw [eqn]
  refine ⟨hi.const_mul P,?_⟩
  rw [integral_const_mul,val]
  have power : b^(-(1+3/2):ℝ)=(2*σ)^5 := by
    rw [show b=((2*σ)^2)⁻¹ by dsimp [b]; ring,Real.inv_rpow (by positivity),←Real.rpow_natCast _ 2,
      ←Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg (by positivity : 0≤2*σ)]
  rw [power]; dsimp [P]; norm_num; field_simp; ring

private theorem envelope_mass (b : NormalReciprocalBasis) {σ : ℝ} (hs : 0<σ) (x : OSFourSpace) :
    (∫⁻ y in ZSpan.fundamentalDomain b,liftEnvelope b σ (y-x))=ENNReal.ofReal (2*Gamma (5/2)/σ) := by
  let L := NormalReciprocalLattice b
  letI : MeasurableVAdd L OSFourSpace := inferInstanceAs (MeasurableVAdd (NormalReciprocalLattice b).toAddSubgroup OSFourSpace)
  letI : VAddInvariantMeasure L OSFourSpace volume := inferInstanceAs (VAddInvariantMeasure (NormalReciprocalLattice b).toAddSubgroup OSFourSpace volume)
  let f := fun z : OSFourSpace => ENNReal.ofReal (liftSize σ z)
  have mf : Measurable f := by unfold f liftSize density wilsonHeatWindow; fun_prop
  have eqn y : liftEnvelope b σ (y-x)=∑' k : L, f (((k:OSFourSpace)+y)-x) := by simp [L,liftEnvelope,f,add_sub_assoc]
  simp_rw [eqn]
  rw [lintegral_tsum (f:=fun (k : L) (z : OSFourSpace) => f (((k:OSFourSpace)+z)-x)) (fun k => (mf.comp ((measurable_const.add measurable_id).sub_const x)).aemeasurable)]
  refine ((ZSpan.isAddFundamentalDomain b volume).lintegral_eq_tsum'' (fun z => f (z-x))).symm.trans ?_
  rw [show (∫⁻ z,f (z-x))=∫⁻ z,f z from lintegral_add_right_eq_self _ (-x)]
  obtain ⟨hi,val⟩ := relative_chord_lift_mass hs
  rw [←val,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => by dsimp [liftSize,density,wilsonHeatWindow]; positivity)]

/-- The row integral of the relative endpoint kernel on the torus is at
most 4Γ(5/2)/σ, for every base point and every real Wilson phase. -/
theorem relative_chord_endpoint_row (b : NormalReciprocalBasis) {σ : ℝ} (hs : 0<σ) (e : ℝ)
    (A : OSFourSpace→OSFourSpace) (x : OSFourSpace) :
    (∫⁻ y in ZSpan.fundamentalDomain b,‖relativeChordEndpoint b σ e A x y‖ₑ) ≤
      2*ENNReal.ofReal (2*Gamma (5/2)/σ) := by
  apply (lintegral_mono (endpoint_envelope b hs e A x)).trans_eq
  rw [lintegral_const_mul' _ _ (by norm_num),envelope_mass b hs]

/-- For every unnormalized incoming unit-modulus wave and spin entry,
the actual integral against the Wilson difference exists. The squared
output cost, integrated over its base point, is O(V/σ²). -/
theorem relative_chord_column_budget (b : NormalReciprocalBasis) {σ : ℝ} (hs : 0<σ) (e : ℝ)
    {A : OSFourSpace→OSFourSpace} (hA : Continuous A) (ψ : OSFourSpace→ℂ) (mψ : Measurable ψ)
    (unit : ∀ y,‖ψ y‖=1) (i j : Fin 4) :
    let S := ZSpan.fundamentalDomain b
    let F := fun x y => ψ y*relativeChordEndpoint b σ e A x y (i,j)
    (∀ x,IntegrableOn (F x) S) ∧
      (∫⁻ x in S, ‖∫ y in S,F x y‖ₑ^2) ≤ volume S*(2*ENNReal.ofReal (2*Gamma (5/2)/σ))^2 := by
  intro S F
  have mb (x : OSFourSpace) (a : ℝ) : Measurable (fun y => endpointSpin b σ a A x y (i,j)) := by
    change Measurable ((fun p : OSFourSpace×OSFourSpace => endpointSpin b σ a A p.1 p.2 (i,j)) ∘ Prod.mk x)
    exact (endpoint_entry_measurable b hs a hA i j).comp (measurable_prodMk_left (x:=x))
  have m (x) : Measurable (F x) := by
    change Measurable (fun y => ψ y*(endpointSpin b σ e A x y (i,j)-endpointSpin b σ 0 A x y (i,j)))
    exact mψ.mul ((mb x e).sub (mb x 0))
  have bd x y : ‖F x y‖ₑ≤‖relativeChordEndpoint b σ e A x y‖ₑ := by
    simp only [F,←ofReal_norm_eq_enorm,norm_mul,unit,one_mul]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ _)
  have cost x := (lintegral_mono (μ:=volume.restrict S) (bd x)).trans (relative_chord_endpoint_row b hs e A x)
  refine ⟨fun x => ⟨(m x).aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ((cost x).trans_lt (by finiteness))⟩,?_⟩
  exact (lintegral_mono fun x => pow_le_pow_left' ((enorm_integral_le_lintegral_enorm (F x)).trans (cost x)) 2).trans_eq
    (by simp [mul_comm])

/-- The same difference of periodic phased and reference kernels has
full squared spin-kernel mass O(σ⁻⁶), uniformly in the real field. -/
theorem relative_chord_endpoint_square (b : NormalReciprocalBasis) :
    ∃ C>0, ∀ σ∈Ioc (0:ℝ) 1, ∀ (e : ℝ) (A : OSFourSpace→OSFourSpace),
    let S := ZSpan.fundamentalDomain b
    (∫⁻ x in S, ∫⁻ y in S,‖relativeChordEndpoint b σ e A x y‖ₑ^2) ≤
      volume S*ENNReal.ofReal (C/σ^6) := by
  obtain ⟨B,c,hB,hc,H⟩ := full_lift_upper b
  refine ⟨4*(1+B)/(16*π^2),by positivity,?_⟩
  intro σ hs e A S
  have s := hs.1
  have each (x) : (∫⁻ y in S,‖relativeChordEndpoint b σ e A x y‖ₑ^2) ≤
      4*ENNReal.ofReal (liftDiagonal σ*(1+B*exp (-c/σ^2))) := by
    have h := lintegral_mono (μ:=volume.restrict S) fun y => pow_le_pow_left' (endpoint_envelope b s e A x y) 2
    simp only [mul_pow,show (2:ℝ≥0∞)^2=4 by norm_num] at h
    rw [lintegral_const_mul' _ _ (by norm_num),shifted_cell_square b σ x] at h
    exact h.trans (mul_le_mul_left' (H σ s hs.2) _)
  have small := mul_le_of_le_one_right hB (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg σ)))
  have budget := mul_le_mul_of_nonneg_left (add_le_add_left small 1) (show 0≤liftDiagonal σ by dsimp [liftDiagonal]; positivity)
  have val : (4:ℝ)* (liftDiagonal σ*(1+B))=(4*(1+B)/(16*π^2))/σ^6 := by dsimp [liftDiagonal]; ring
  have bound := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left budget (by norm_num : (0:ℝ)≤4))
  rw [val,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_ofNat] at bound
  exact (lintegral_mono fun x => (each x).trans bound).trans_eq (by simp [mul_comm])

end UV.RelativeSoft
