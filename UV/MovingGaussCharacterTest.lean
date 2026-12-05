import UV.MovingGaussPhysicalGauge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! Real Fourier quadratures of the smooth zero-mean Gauss gauge group on
the rectangular position cell, with its normalized volume measure. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ContDiff ComplexConjugate
namespace UV.MovingGauss
open UV.SectorPlane

abbrev reciprocalSpacing (L : Fin 3 → ℝ) := fun i => 2*Real.pi/L i

private def modeChar (L : Fin 3 → ℝ) (k : OrderedHopWinding) (x : Spatial) :=
  phase ⟪orderedTorusMomentum (reciprocalSpacing L) k,x⟫_ℝ

private theorem oneChar {L : ℝ} (hL : 0<L) (n : ℤ) :
    (∫ x in Ico 0 L, phase ((2*Real.pi/L*n)*x)) = if n=0 then (L:ℂ) else 0 := by
  rw [Measure.restrict_congr_set (μ:=volume) Ico_ae_eq_Ioc,
    ←intervalIntegral.integral_of_le hL.le]
  by_cases h : n = 0
  · simp [h,phase_zero]
  rw [if_neg h]
  let c : ℂ := ((2*Real.pi/L*n:ℝ):ℂ)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hL.ne') (Int.cast_ne_zero.mpr h))) Complex.I_ne_zero
  have hf (x : ℝ) : phase ((2*Real.pi/L*n)*x) = Complex.exp (c*x) := by
    unfold phase c
    push_cast
    ring_nf
  simp_rw [hf]
  rw [integral_exp_mul_complex hc]
  have hp : c*L = (n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    dsimp [c]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
  simp [hp,Complex.exp_int_mul_two_pi_mul_I]

private theorem modeChar_prod (L : Fin 3 → ℝ) (k : OrderedHopWinding) (x : Spatial) :
    modeChar L k x = ∏ i, phase ((2*Real.pi/L i*k i)*x i) := by
  simp only [modeChar,phase,PiLp.inner_apply,orderedTorusMomentum,
    reciprocalSpacing,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  congr 1
  funext i
  congr 2
  change ((x i * (2*Real.pi/L i*(k i:ℝ)):ℝ):ℂ) = _
  push_cast
  ring

private theorem rawCellChar (L : Fin 3 → ℝ) (hL : ∀i,0<L i) (k : OrderedHopWinding) :
    (∫ x in twoBandTorusCell (L 0) (L 1) (L 2), modeChar L k x) =
      if k=0 then ((∏i,L i : ℝ):ℂ) else 0 := by
  let E := (EuclideanSpace.measurableEquiv (Fin 3)).symm
  let S := twoBandTorusCell (L 0) (L 1) (L 2)
  have cells : E ⁻¹' S = Set.univ.pi (fun i => Ico 0 (L i)) := by
    ext x
    change (x 0 ∈ _ ∧ x 1 ∈ _ ∧ x 2 ∈ _) ↔ ∀ i ∈ Set.univ, x i ∈ Ico 0 (L i)
    constructor
    · rintro ⟨h0,h1,h2⟩ i -
      fin_cases i <;> assumption
    · intro h
      exact ⟨h 0 trivial,h 1 trivial,h 2 trivial⟩
  have e := (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).symm
  change (∫ x in S, modeChar L k x) = _
  rw [←e.setIntegral_preimage_emb E.measurableEmbedding]
  change (∫ x in E ⁻¹' S, modeChar L k (E x)) = _
  rw [cells,volume_pi,Measure.restrict_pi_pi]
  simp_rw [modeChar_prod]
  change (∫ x : Fin 3 → ℝ, ∏ i, phase ((2*Real.pi/L i*k i)*x i) ∂_) = _
  rw [integral_fintype_prod_eq_prod (fun (i : Fin 3) (t : ℝ) => phase ((2*Real.pi/L i*k i)*t))]
  simp_rw [oneChar (hL _)]
  by_cases h : k=0
  · simp [h]
  rw [if_neg h]
  obtain ⟨i,hi⟩ : ∃ i,k i ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem normalizedCell_character (L : Fin 3 → ℝ) (hL : ∀i,0<L i) (k : OrderedHopWinding) :
    (∫ x, phase ⟪orderedTorusMomentum (reciprocalSpacing L) k,x⟫_ℝ ∂normalizedCell L) =
      if k=0 then 1 else 0 := by
  change (∫ x, modeChar L k x ∂normalizedCell L) = _
  rw [normalizedCell,integral_smul_measure,rawCellChar L hL,ENNReal.toReal_ofReal (inv_nonneg.mpr (Finset.prod_pos (fun i _ => hL i)).le)]
  by_cases h : k=0
  · simp only [h,Complex.real_smul,Complex.ofReal_inv]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Finset.prod_pos (fun i _ => hL i)).ne')
  · simp [h]


private theorem momentum_add (δ : Fin 3 → ℝ) (n k : OrderedHopWinding) :
    orderedTorusMomentum δ (n+k) = orderedTorusMomentum δ n + orderedTorusMomentum δ k := by
  ext i
  change δ i*(((n i+k i:ℤ):ℝ)) = δ i*(n i:ℝ) + δ i*(k i:ℝ)
  push_cast
  ring

private theorem momentum_neg (δ : Fin 3 → ℝ) (k : OrderedHopWinding) :
    orderedTorusMomentum δ (-k) = -orderedTorusMomentum δ k := by
  ext i
  change δ i*(((-k i:ℤ):ℝ)) = -(δ i*(k i:ℝ))
  simp

private theorem modeChar_mul (L : Fin 3 → ℝ) (m n : OrderedHopWinding) (x : Spatial) :
    modeChar L m x * modeChar L n x = modeChar L (m+n) x := by
  simp [modeChar,momentum_add,inner_add_left,phase_add]

private theorem modeChar_conj (L : Fin 3 → ℝ) (k : OrderedHopWinding) (x : Spatial) :
    conj (modeChar L k x) = modeChar L (-k) x := by
  simp [modeChar,momentum_neg,phase,← Complex.exp_conj]

private theorem char_integrable (L : Fin 3 → ℝ) (hL : ∀i,0<L i) (k : OrderedHopWinding) :
    Integrable (modeChar L k) (normalizedCell L) := by
  have H := normalizedCell_character L hL 0
  have h0 : orderedTorusMomentum (reciprocalSpacing L) 0 = 0 := by
    ext i
    change _*((((0:OrderedHopWinding) i):ℤ):ℝ) = (0:ℝ)
    simp
  simp only [h0,inner_zero_left,phase_zero,if_true] at H
  have hi : Integrable (fun _ : Spatial => (1:ℂ)) (normalizedCell L) := by
    by_contra hn
    rw [integral_undef hn] at H
    exact zero_ne_one H
  apply hi.norm.mono' (show Continuous (modeChar L k) by unfold modeChar phase; fun_prop).aestronglyMeasurable
  filter_upwards with x
  simp [modeChar]

private theorem char_period (L : Fin 3 → ℝ) (hL : ∀i,0<L i) (k : OrderedHopWinding)
    (i : Fin 3) (x : Spatial) : modeChar L k (x+EuclideanSpace.single i (L i)) = modeChar L k x := by
  simp only [modeChar,inner_add_right,phase_add,EuclideanSpace.inner_single_right]
  change _ * phase (L i * (2*Real.pi/L i*(k i:ℝ))) = _
  have h : L i * (2*Real.pi/L i*(k i:ℝ)) = (k i:ℝ)*(2*Real.pi) := by
    field_simp [(hL i).ne']
  simp [h,phase, mul_assoc]
  simpa only [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (k i)

/-- The smooth real cosine/sine quadrature at the signed reciprocal momentum k. -/
def physicalQuadrature (L : Fin 3 → ℝ) (hL : ∀i, 0<L i) (k : NonzeroMode) (z : ℂ) : smoothGauge L :=
  ⟨fun x => (z*modeChar L (-k.val) x).re, by
    refine ⟨?_,fun i x => by dsimp only; rw [char_period L hL],?_,?_⟩
    · change ContDiff ℝ ∞ (Complex.reCLM ∘ fun x => z*modeChar L (-k.val) x)
      apply Complex.reCLM.contDiff.comp
      have H : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ fun (x : Spatial) => ⟪orderedTorusMomentum (reciprocalSpacing L) (-k.val),x⟫_ℝ) :=
        Complex.ofRealCLM.contDiff.comp (innerSL ℝ _).contDiff
      unfold modeChar phase
      exact contDiff_const.mul ((H.mul contDiff_const).cexp)
    · exact ((char_integrable L hL (-k.val)).const_mul z).re
    · rw [show (∫ x, (z*modeChar L (-k.val) x).re ∂normalizedCell L) =
          (∫ x, z*modeChar L (-k.val) x ∂normalizedCell L).re from
          integral_re ((char_integrable L hL (-k.val)).const_mul z), integral_const_mul]
      have h := normalizedCell_character L hL (-k.val)
      change (∫ x, modeChar L (-k.val) x ∂normalizedCell L) = _ at h
      simp [h,k.property]⟩

theorem physicalQuadrature_apply (L : Fin 3 → ℝ) (hL : ∀i,0<L i) (k : NonzeroMode) (z : ℂ)
    (x : Spatial) : (physicalQuadrature L hL k z).val x =
      (z * phase (-⟪orderedTorusMomentum (reciprocalSpacing L) k.val,x⟫_ℝ)).re := by
  simp [physicalQuadrature,modeChar,momentum_neg]

/-- Both halves of a real Fourier quadrature, including the reflected winding. -/
theorem physicalQuadrature_coefficient (L : Fin 3 → ℝ) (hL : ∀i,0<L i)
    (k : NonzeroMode) (z : ℂ) (n : NonzeroMode) :
    (torusGaugeCoefficients L (reciprocalSpacing L) (physicalQuadrature L hL k z)).val n =
      (if n.val=k.val then z/2 else 0) + (if n.val= -k.val then conj z/2 else 0) := by
  change (∫ x, (((z*modeChar L (-k.val) x).re:ℝ):ℂ)*modeChar L n.val x ∂normalizedCell L) = _
  have H (x : Spatial) : (((z*modeChar L (-k.val) x).re:ℝ):ℂ)*modeChar L n.val x =
      (z/2)*modeChar L (-k.val+n.val) x + (conj z/2)*modeChar L (k.val+n.val) x := by
    rw [Complex.re_eq_add_conj,map_mul,modeChar_conj,neg_neg,←modeChar_mul,←modeChar_mul]
    ring
  simp_rw [H]
  rw [integral_add ((char_integrable L hL _).const_mul _) ((char_integrable L hL _).const_mul _),
    integral_const_mul,integral_const_mul]
  have hi (j : OrderedHopWinding) : (∫ x, modeChar L j x ∂normalizedCell L) = if j=0 then 1 else 0 :=
    normalizedCell_character L hL j
  rw [hi,hi]
  have h₁ : -k.val+n.val=0 ↔ n.val=k.val := by abel_nf; constructor <;> intro h <;> abel_nf at * <;> linear_combination (norm := abel_nf) h
  have h₂ : k.val+n.val=0 ↔ n.val= -k.val := by constructor <;> intro h <;> linear_combination (norm := abel_nf) h
  rw [if_congr h₁ rfl rfl,if_congr h₂ rfl rfl]
  split_ifs <;> ring


/-- The heat readout of the signed real quadrature is the measured character
itself. The two opposite reciprocal windings contribute one half each. -/
theorem poisson_quadrature (L : Fin 3 → ℝ) (hL : ∀i,0<L i) (k : NonzeroMode) (z : ℂ)
    (x : Spatial) (a : ℝ) :
    poissonReadout (reciprocalSpacing L)
      (torusGaugeCoefficients L (reciprocalSpacing L) (physicalQuadrature L hL k z)).val x a =
      measuredCharacter a (orderedTorusMomentum (reciprocalSpacing L) k.val) x z := by
  classical
  let j : NonzeroMode := ⟨-k.val,neg_ne_zero.mpr k.property⟩
  have hd : k.val ≠ -k.val := by
    intro h
    apply k.property
    funext i
    have hi := congrFun h i
    change k.val i = -(k.val i) at hi
    change k.val i = 0
    omega
  have hkj : k ≠ j := fun h => hd (congrArg Subtype.val h)
  let C := (torusGaugeCoefficients L (reciprocalSpacing L) (physicalQuadrature L hL k z)).val
  have hk : C k = z/2 := by simp [C,physicalQuadrature_coefficient,hd]
  have hj : C j = conj z/2 := by simp [C,j,physicalQuadrature_coefficient,Ne.symm hd]
  unfold poissonReadout
  change (∑' n, measuredCharacter a (orderedTorusMomentum (reciprocalSpacing L) n.val) x (C n)) = _
  rw [tsum_eq_sum (s:={k,j}) (fun n hn => ?_),Finset.sum_pair hkj,hk,hj]
  · change Real.exp _*(z/2*phase (-⟪orderedTorusMomentum (reciprocalSpacing L) k.val,x⟫_ℝ)).re +
      Real.exp _*(conj z/2 * phase (-⟪orderedTorusMomentum (reciprocalSpacing L) (-k.val),x⟫_ℝ)).re = _
    simp only [j,momentum_neg,norm_neg,inner_neg_left,neg_neg]
    have hconj := modeChar_conj L (-k.val) x
    simp only [modeChar,momentum_neg,inner_neg_left,neg_neg] at hconj
    rw [←hconj]
    change Real.exp _ * _ + Real.exp _ * _ = Real.exp _ * _
    rw [←mul_add]
    congr 1
    set θ := phase (-⟪orderedTorusMomentum (reciprocalSpacing L) k.val,x⟫_ℝ)
    simp [Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im]
    ring
  · have hnk : n.val ≠ k.val := fun h => hn (by simp [Subtype.ext h])
    have hnj : n.val ≠ -k.val := fun h => hn (by simp [show n=j from Subtype.ext h])
    simp [C,physicalQuadrature_coefficient,hnk,hnj]

end UV.MovingGauss
