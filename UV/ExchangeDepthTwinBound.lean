import UV.ExchangeDepthTwin

/-! Products of arbitrary marked direct-return envelopes remain integrable even for overlapping charged intervals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

theorem factor_bound (hd : 0<d) (hk : 0<κ) (hm : 0<m) (a : ℝ) (n : ℕ) :
    ∃ G : ReturnMarks → ℝ, Integrable G (marks d) ∧
    ∀ q : ReturnHistory T, q.1.1∈returnTimes T →
    (∀ v∈Icc 0 T,q.1.2.val v≤1) → ∀ R, Controlled q.1.1.1 q.1.1.2 q.1.2 R →
      0≤G q.2 ∧ factor d κ m a n q ≤ G q.2*strength a n q.1 R := by
  obtain ⟨D,hD,c⟩ := switch_cost_bound (T:=T) hd
  obtain ⟨G,iG,g⟩ := heat_envelope (T:=T) hd hk hm (3*n)
  refine ⟨_,iG.const_mul ((3+D)^n),?_⟩
  intro q slab wall R h
  have hs := switch_times slab
  obtain ⟨hF,len,cost⟩ := c q slab wall R h
  obtain ⟨pg,hg⟩ := g q slab ⟨q.1.2.property _ hs.1,wall _ hs.1⟩
    ⟨q.1.2.property _ hs.2,wall _ hs.2⟩
  let F := chartEnergy d q
  have hR := h.1
  have e : F≤F^3*R^2 := (le_self_pow₀ hF (by decide : (3:ℕ)≠0)).trans
    (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hF) _) (one_le_pow₀ hR))
  have sz : size d q ≤ (3+D)*F^3*R^2 := by
    unfold size
    unfold F at *
    linarith only [cost,e,hF,len]
  let K := exp (-(a*switchAction q.1.1.1 q.1.1.2 q.1.2))
  have pK : 0≤K := exp_nonneg _
  have w := return_weight_nonneg κ m d q
  refine ⟨mul_nonneg (by positivity) pg,?_⟩
  calc
    _ ≤ returnWeight κ m d q*K*((3+D)*F^3*R^2)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (size_one hd q)) sz _)
        (mul_nonneg w pK)
    _ = ((3+D)^n*((R^2)^n*K)) * (returnWeight κ m d q*F^(3*n)) := by simp only [mul_pow]; ring
    _ ≤ ((3+D)^n*((R^2)^n*K)) * (G q.2 * (lastR q)⁻¹^2) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by dsimp [strength,lastR,K]; ring

theorem twin_envelope (hT : 0<T) (hd : 0<d) (hk : 0<κ) (hm : 0<m)
    {ℓ : ℤ} (hl : ℓ≠0) (n : ℕ) :
    Integrable (fun q => factor d κ m ((ℓ:ℝ)^2) n (left q) *
      factor d κ m ((ℓ:ℝ)^2) n (right q)) (twinLaw hT d) := by
  have ha : 0<(ℓ:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hl)
  obtain ⟨H,iH,hH⟩ := square_majorant hT ha n
  obtain ⟨G,iG,g⟩ := factor_bound (T:=T) hd hk hm ((ℓ:ℝ)^2) n
  let f := factor (T:=T) d κ m ((ℓ:ℝ)^2) n
  have mf : Measurable f := factor_meas hd _ _ _ _
  apply (((radLifts hT).1 H iH).mul_prod (iG.mul_prod iG)).mono'
    (((mf.comp left_meas).mul (mf.comp right_meas)).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((radLifts hT).2 _ hH)] with q hq
  obtain ⟨⟨s₀,w₀,R₀,c₀,b₀⟩,s₁,w₁,R₁,c₁,b₁⟩ := hq
  obtain ⟨p₀,t₀⟩ := g (left q) s₀ w₀ R₀ c₀
  obtain ⟨p₁,t₁⟩ := g (right q) s₁ w₁ R₁ c₁
  let U := strength ((ℓ:ℝ)^2) n (leftRad q.1) R₀
  let V := strength ((ℓ:ℝ)^2) n (rightRad q.1) R₁
  have nn (p : ReturnHistory T) : 0≤f p := factor_nonneg hd ..
  have major : U*V ≤ H (leftRad q.1) + H (rightRad q.1) := by
    change U^2 ≤ _ at b₀
    change V^2 ≤ _ at b₁
    nlinarith only [b₀,b₁,sq_nonneg (U-V),sq_nonneg U,sq_nonneg V]
  change ‖f (left q)*f (right q)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (nn _) (nn _))]
  calc
    _ ≤ G (left q).2*U * (G (right q).2*V) := mul_le_mul t₀ t₁ (nn _) ((nn _).trans t₀)
    _ = U*V*(G (left q).2 * G (right q).2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right major (mul_nonneg p₀ p₁)

end UV.BandExchange
