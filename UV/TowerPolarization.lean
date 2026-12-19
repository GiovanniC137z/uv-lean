import UV.MassTowerGap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
open MeasureTheory UV.SectorPlane
open scoped ComplexInnerProductSpace ENNReal
namespace UV.MassTower
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The sign projections of a gapped band, tested on vectors in its domain.
Only the values of the unbounded Hamiltonian on the onsite basis are needed. -/
structure Filled (P : H →L[ℂ] H) : Prop where
  idem : ∀ u, P (P u) = P u
  symm : ∀ u v, ⟪P u,v⟫ = ⟪u,P v⟫

theorem Filled.cross {P : H →L[ℂ] H} (h : Filled P) (u : H) :
    ⟪P u,u⟫.re = ‖P u‖^2 := by
  have he := h.symm (P u) u
  rw [h.idem] at he
  rw [he]
  rw [inner_self_eq_norm_sq_to_K]
  change ((↑‖P u‖ : ℂ)^2).re = _
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem Filled.complement {P : H →L[ℂ] H} (h : Filled P) : Filled (1-P) := by
  constructor
  · intro u
    simp [map_sub,h.idem]
  · intro u v
    simp [inner_sub_left,inner_sub_right,h.symm]

theorem Filled.contract {P : H →L[ℂ] H} (h : Filled P) (u : H) : ‖P u‖ ≤ ‖u‖ := by
  have hv : ⟪P u,u⟫.re ≤ ‖P u‖*‖u‖ := re_inner_le_norm (𝕜:=ℂ) _ _
  rw [h.cross] at hv
  nlinarith [norm_nonneg u]

theorem leakage {P : H →L[ℂ] H} (h : Filled P) {m w : ℝ} (hm : 0<m) (hw : m≤w)
    (u f : H) (sign : ⟪P u,w • u + f⟫.re ≤ 0) :
    ‖P u‖ ≤ m⁻¹ * ‖f‖ := by
  rw [inner_add_right,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,Complex.add_re,
    Complex.mul_re,h.cross] at sign
  change (w:ℂ).re * _ - (w:ℂ).im * _ + _ ≤ _ at sign
  rw [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at sign
  have he := (Complex.abs_re_le_norm ⟪P u,f⟫).trans (norm_inner_le_norm _ _)
  rw [←div_eq_inv_mul,le_div_iff₀ hm]
  by_cases z : ‖P u‖ = 0
  · rw [z,zero_mul]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
  nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg ‖P u‖),neg_le_of_abs_le he]


/-- The onsite basis diagonalizes the free Hamiltonian. D is its interacting
value on one basis vector, f the entire hopping column on that vector. -/
theorem column_bound {P Q : H →L[ℂ] H} (h : Filled P)
    {m w : ℝ} (hm : 0<m) (hw : m≤w) (u D f : H)
    (slot : (Q u = 0 ∧ D = w • u + f) ∨ (Q u = u ∧ D = -(w • u) + f))
    (neg : ⟪P u,D⟫.re ≤ 0) (pos : 0 ≤ ⟪(1-P) u,D⟫.re) :
    ‖(P-Q) u‖ ≤ m⁻¹ * ‖f‖ := by
  rw [ContinuousLinearMap.sub_apply]
  rcases slot with ⟨e,rfl⟩ | ⟨e,rfl⟩
  · rw [e,sub_zero]
    exact leakage h hm hw u f neg
  · rw [e,norm_sub_rev]
    have hl := leakage h.complement hm hw u (-f) (by
      rw [show w • u + -f = -(-(w • u) + f) by abel,inner_neg_right,Complex.neg_re]
      exact neg_nonpos.mpr pos)
    simpa using hl

def hsSq (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (‖T (b i)‖^2)

/-- The basis can contain infinitely many levels in both slots. The
decay hypothesis is the preceding Fourier estimate for the full hop. -/
theorem integrated_polarization [Countable ι] (b : HilbertBasis ι ℂ H)
    (P K : Spatial → H →L[ℂ] H) (Q : H →L[ℂ] H)
    (D : Spatial → ι → H) (w : Spatial → ι → ℝ)
    {m C : ℝ} (hm : 0<m) (hw : ∀ k i, m≤w k i) (hp : ∀ k, Filled (P k))
    (slot : ∀ k i, (Q (b i) = 0 ∧ D k i = w k i • b i + K k (b i)) ∨
      (Q (b i) = b i ∧ D k i = -(w k i • b i) + K k (b i)))
    (neg : ∀ k i, ⟪P k (b i),D k i⟫.re ≤ 0)
    (pos : ∀ k i, 0 ≤ ⟪(1-P k) (b i),D k i⟫.re)
    (hmz : ∀ i, Measurable fun k => ‖(P k-Q) (b i)‖^2)
    (tail : ∀ k, hsSq b (K k) ≤ ENNReal.ofReal (C * (1+‖k‖)^(-(26:ℝ)))) :
    (∫⁻ k, hsSq b (P k-Q)) < ⊤ ∧
    (∀ k, Summable fun i => ‖(P k-Q) (b i)‖^2) ∧
    Integrable (fun k => ∑' i, ‖(P k-Q) (b i)‖^2) := by
  have hd : (Module.finrank ℝ Spatial : ℝ) < 26 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hi := ((integrable_one_add_norm (μ:=volume) hd).const_mul C).const_mul (m⁻¹^2)
  let cost := fun k : Spatial => m⁻¹^2 * (C * (1+‖k‖)^(-(26:ℝ)))
  have bound (k) : hsSq b (P k-Q) ≤ ENNReal.ofReal ‖cost k‖ := by
    calc
      hsSq b (P k-Q) ≤ ENNReal.ofReal (m⁻¹^2) * hsSq b (K k) := by
        rw [hsSq,hsSq,←ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro i
        rw [← ENNReal.ofReal_mul (sq_nonneg _),←mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
          (column_bound (hp k) hm (hw k i) (b i) (D k i) _ (slot k i) (neg k i) (pos k i)) 2)
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (tail k) (zero_le _)).trans ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        unfold cost
        rw [Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have fin : (∫⁻ k, hsSq b (P k-Q)) < ⊤ :=
    (lintegral_mono bound).trans_lt ((hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral)
  have sums (k) : Summable fun i => ‖(P k-Q) (b i)‖^2 := by
    have h := (bound k).trans_lt ENNReal.ofReal_lt_top
    unfold hsSq at h
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h.ne
  have meas : Measurable fun k => hsSq b (P k-Q) :=
    Measurable.ennreal_tsum (fun i => (hmz i).ennreal_ofReal)
  refine ⟨fin,sums,(integrable_toReal_of_lintegral_ne_top meas.aemeasurable fin.ne).congr ?_⟩
  filter_upwards with k
  simp only [hsSq,←ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (sums k),
    ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))]


private theorem parseval_sq (b : HilbertBasis ι ℂ H) (v : H) :
    (∑' i, ENNReal.ofReal (‖⟪v,b i⟫‖^2)) = ENNReal.ofReal (‖v‖^2) := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hs₀ := lp.hasSum_norm h2 (b.repr v)
  have he : ∀ i, ‖⟪v,b i⟫‖ = ‖b.repr v i‖ := by
    intro i
    rw [b.repr_apply_apply,norm_inner_symm]
  simp_rw [he]
  have hs : HasSum (fun i => ‖b.repr v i‖ ^ (2 : ℕ)) (‖v‖ ^ (2 : ℕ)) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using hs₀
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]

/-- Sum the squared identity-density amplitudes from occupied to empty
states, with the same optical scalar in every internal channel. -/
def transitionSum (b : HilbertBasis ι ℂ H) (P Q : H →L[ℂ] H) (a : ℂ) :=
  ∑' i, ∑' j, ENNReal.ofReal (‖⟪a • P (b i),(1-Q) (b j)⟫‖^2)

theorem transition_weight (b : HilbertBasis ι ℂ H) (P : Spatial → H →L[ℂ] H)
    (hp : ∀ k, Filled (P k)) (p : Spatial) (a : ℂ) :
    (∫⁻ k, transitionSum b (P k) (P (k+p)) a) =
      ENNReal.ofReal (‖a‖^2) * ∫⁻ k, hsSq b ((1-P (k+p)) ∘L P k) := by
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro k
  rw [transitionSum,hsSq,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  simp_rw [←(hp (k+p)).complement.symm,parseval_sq,map_smul,norm_smul,mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _),ContinuousLinearMap.comp_apply]

theorem transition_bound (b : HilbertBasis ι ℂ H) (P Q R : H →L[ℂ] H)
    (hq : Filled Q) :
    hsSq b ((1-Q) ∘L P) ≤ 2 * (hsSq b (P-R) + hsSq b (Q-R)) := by
  unfold hsSq
  rw [← ENNReal.tsum_add,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  have step : ‖(1-Q) (P (b i))‖ ≤ ‖(P-R) (b i)‖ + ‖(Q-R) (b i)‖ := by
    have h := hq.complement.contract ((P-R) (b i) - (Q-R) (b i))
    apply le_trans _ (norm_sub_le _ _)
    simpa [map_sub,hq.idem] using h
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    ContinuousLinearMap.comp_apply]
  apply ENNReal.ofReal_le_ofReal
  apply (pow_le_pow_left₀ (norm_nonneg _) step 2).trans
  nlinarith [sq_nonneg (‖(P-R) (b i)‖ - ‖(Q-R) (b i)‖)]


theorem integrated_transition_bound [Countable ι] (b : HilbertBasis ι ℂ H)
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (P : Spatial → H →L[ℂ] H) (Q : H →L[ℂ] H) (hp : ∀ k, Filled (P k))
    (hm : ∀ i, Measurable fun k => P k (b i)) (p : Spatial) :
    (∫⁻ k, hsSq b ((1-P (k+p)) ∘L P k)) ≤ 4 * ∫⁻ k, hsSq b (P k-Q) := by
  let L := fun k => hsSq b (P k-Q)
  have hL : Measurable L := by
    unfold L hsSq
    apply Measurable.ennreal_tsum
    intro i
    simp only [ContinuousLinearMap.sub_apply]
    exact (((hm i).sub measurable_const).norm.pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ k, 2 * (L k + L (k+p)) := lintegral_mono fun k =>
      transition_bound b (P k) (P (k+p)) Q (hp _)
    _ = 4 * ∫⁻ k, L k := by
      rw [lintegral_const_mul' _ _ (by simp),lintegral_add_left hL,
        lintegral_add_right_eq_self L p,←two_mul,←mul_assoc]
      norm_num


theorem reverse_columns (b : HilbertBasis ι ℂ H) {P Q : H →L[ℂ] H}
    (hp : Filled P) (hq : Filled Q) :
    hsSq b (Q ∘L (1-P)) = hsSq b ((1-P) ∘L Q) := by
  unfold hsSq
  simp_rw [←parseval_sq b,ContinuousLinearMap.comp_apply]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro i
  apply tsum_congr
  intro j
  rw [hq.symm, hp.complement.symm,norm_inner_symm]

theorem two_transfers (b : HilbertBasis ι ℂ H) {P Q : H →L[ℂ] H}
    (hp : Filled P) (hq : Filled Q) :
    hsSq b (P-Q) = hsSq b ((1-Q) ∘L P) + hsSq b ((1-P) ∘L Q) := by
  rw [←reverse_columns b hp hq,hsSq,hsSq,hsSq,←ENNReal.tsum_add]
  apply tsum_congr
  intro i
  have ortho : ⟪(1-Q) (P (b i)), -(Q ((1-P) (b i)))⟫ = 0 := by
    rw [inner_neg_right,hq.complement.symm]
    simp [hq.idem]
  have e : (P-Q) (b i) = (1-Q) (P (b i)) + -(Q ((1-P) (b i))) := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub]
    abel
  rw [e,pow_two,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ortho,
    norm_neg,←pow_two,←pow_two,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rfl

theorem paired_weight [Countable ι] (b : HilbertBasis ι ℂ H)
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (P : Spatial → H →L[ℂ] H) (hp : ∀ k, Filled (P k))
    (hm : Measurable fun z : Spatial × H => P z.1 z.2) (p : Spatial) :
    let W := fun q => ∫⁻ k, hsSq b ((1-P (k+q)) ∘L P k)
    W p + W (-p) = ∫⁻ k, hsSq b (P k-P (k+p)) := by
  intro W
  have meas : Measurable fun k => hsSq b ((1-P (k+p)) ∘L P k) := by
    unfold hsSq
    apply Measurable.ennreal_tsum
    intro i
    have a : Measurable fun k => P k (b i) :=
      hm.comp (measurable_id.prodMk measurable_const)
    have c : Measurable fun k => P (k+p) (P k (b i)) :=
      hm.comp ((measurable_id.add_const p).prodMk a)
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply]
    exact ((a.sub c).norm.pow_const 2).ennreal_ofReal
  have e : W (-p) = ∫⁻ k, hsSq b ((1-P k) ∘L P (k+p)) := by
    unfold W
    rw [←lintegral_add_right_eq_self (μ:=volume)
      (fun k => hsSq b ((1-P (k+ -p)) ∘L P k)) p]
    simp only [add_neg_cancel_right]
  rw [e]
  unfold W
  rw [←lintegral_add_left meas]
  exact lintegral_congr fun k => (two_transfers b (hp k) (hp (k+p))).symm

/-- A finite positive spectral band with upper mass-squared bound S
already forces at least linear growth for sufficiently large transfers. -/
theorem positive_band_growth (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {S r : ℝ} (band : ∀ᵐ s ∂ρ, 0≤s ∧ s≤S) (hr : 0<r) (hard : S≤r^2) :
    ρ.real Set.univ / 4 * r ≤ ∫ s, r^2 / (2*Real.sqrt (r^2+s)) ∂ρ := by
  have lo : ∀ᵐ s ∂ρ, r/4 ≤ r^2 / (2*Real.sqrt (r^2+s)) := by
    filter_upwards [band] with s hs
    have pos : 0 < r^2+s := by linarith [sq_pos_of_pos hr,hs.1]
    have h : Real.sqrt (r^2+s) ≤ 2*r :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [hs.2]⟩
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have hi : Integrable (fun s => r^2 / (2*Real.sqrt (r^2+s))) ρ := by
    apply (integrable_const r).mono' ((show Measurable _ by fun_prop).aestronglyMeasurable)
    filter_upwards [band] with s hs
    have pos := hs.1
    have h : r ≤ Real.sqrt (r^2+s) := by
      exact (Real.sqrt_sq hr.le).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right pos))
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    nlinarith
  apply le_trans _ (integral_mono_ae (integrable_const _) hi lo)
  rw [integral_const,smul_eq_mul]
  exact le_of_eq (by ring)


/-- A spectral projection commutes with its Hamiltonian in matrix
elements. If the onsite projection also did, every cross-slot hopping
entry would vanish. The two witnessing labels may vary with momentum. -/
theorem polarization_positive [Countable ι] (b : HilbertBasis ι ℂ H)
    (P : Spatial → H →L[ℂ] H) (Q : H →L[ℂ] H) (D : Spatial → ι → H)
    (hm : ∀ i, Measurable fun k => ‖(P k-Q) (b i)‖^2)
    (comm : ∀ k i j, ⟪P k (b i),D k j⟫ = ⟪D k i,P k (b j)⟫)
    (hop : 0 < volume {k | ∃ i j, Q (b i) = 0 ∧ Q (b j) = b j ∧
      ⟪D k i,b j⟫ ≠ 0}) :
    0 < ∫⁻ k, hsSq b (P k-Q) := by
  have meas : Measurable fun k => hsSq b (P k-Q) :=
    Measurable.ennreal_tsum (fun i => (hm i).ennreal_ofReal)
  rw [lintegral_pos_iff_support meas]
  apply hop.trans_le
  apply measure_mono
  rintro k ⟨i,j,hi,hj,hn⟩
  change hsSq b (P k-Q) ≠ 0
  intro hz
  have eq (r : ι) : P k (b r) = Q (b r) := by
    have h : ENNReal.ofReal (‖(P k-Q) (b r)‖^2) ≤ hsSq b (P k-Q) :=
      ENNReal.le_tsum (f:=fun i => ENNReal.ofReal (‖(P k-Q) (b i)‖^2)) r
    rw [hz,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at h
    have h0 := le_antisymm h (sq_nonneg _)
    simpa [ContinuousLinearMap.sub_apply,sub_eq_zero] using h0
  have e := comm k i j
  rw [eq,eq,hi,hj,inner_zero_left] at e
  exact hn e.symm

/-- Any finite uniform response bound, in particular 4L, is exceeded
by the covariant band contribution at some finite transfer. -/
theorem band_exceeds_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {S : ℝ} (band : ∀ᵐ s ∂ρ, 0≤s ∧ s≤S) (weight : 0 < ρ.real Set.univ)
    (B : ℝ) :
    ∃ r : ℝ, 0 < r ∧ B < ∫ s, r^2 / (2*Real.sqrt (r^2+s)) ∂ρ := by
  obtain ⟨r,hr⟩ := exists_gt (max (Real.sqrt S) (B / (ρ.real Set.univ / 4)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
  have hp := (Real.sqrt_nonneg S).trans_lt h₁
  have hard := (Real.sqrt_le_iff.mp h₁.le).2
  refine ⟨r,hp,lt_of_lt_of_le ?_ (positive_band_growth ρ band hp hard)⟩
  rw [mul_comm]
  exact (div_lt_iff₀ (by positivity : 0 < ρ.real Set.univ / 4)).mp h₂
end UV.MassTower
