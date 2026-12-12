import UV.CTPhotonMixed

/-! A line with b open ends has an explicit W_b bound for every
0 < c < 2a. We can spend either end of this estimate on a tree
restriction, leaving the other summable across the root cut. -/
noncomputable section
open MeasureTheory Real Set
namespace UV.SectorPlane

namespace CTPhoton

variable {v a c : ℝ} (g : GradedGaugeCutoff v)

def price (v a c : ℝ) := gain v * (1+(a-c/2)⁻¹)

theorem price_pos (hv : 0<v) (hc : c<2*a) : 0<price v a c := by
  have : 0<a-c/2 := by linarith
  unfold price gain
  positivity

theorem absorb (v : ℝ) (hc : c<2*a) {p : ℝ} (hp : 0<p) :
    exp (-(2*a*p))*(gain v*(1+p))^2 ≤ price v a c ^ 2 * exp (-(c*p)) := by
  have hd : 0<a-c/2 := by linarith
  have h : (1+p)*exp (-((a-c/2)*p)) ≤ 1+(a-c/2)⁻¹ := by
    have h' := UV.pow_mul_exp_neg_le hd hp.le 1
    norm_num at h'
    rw [add_mul,one_mul]
    exact add_le_add (exp_le_one_iff.mpr (by nlinarith)) h'
  have eq : exp (-(2*a*p)) = exp (-((a-c/2)*p))^2*exp (-(c*p)) := by
    rw [sq,←exp_add,←exp_add]
    congr 1
    ring
  have y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (show 0 ≤ gain v^2 * exp (-(c*p)) by positivity)
  rw [eq]
  unfold price
  convert y using 1 <;> ring

def bulk (v a c t p : ℝ) := price v a c ^ 2 * (exp (-(c*p))/(1+|t|)^2)

theorem raw_bound (e : CTPhoton) (hv : 0<v) (hc : c<2*a)
    (s d : Bool) (q : OSFourSpace) (hp : 0<‖(orderedPhotonChart q).2‖) :
    |e.value g a s d q| ≤ bulk v a c (orderedPhotonChart q).1 ‖(orderedPhotonChart q).2‖ *
      (loss s ‖(orderedPhotonChart q).2‖ * loss d ‖(orderedPhotonChart q).2‖) := by
  let t := (orderedPhotonChart q).1
  let p := ‖(orderedPhotonChart q).2‖
  have h (l r : Option GradedScalarEnd) :
      |exp (-(2*a*p)) * (endpoint g l s t p * endpoint g r d (-t) p)| ≤
      bulk v a c t p * (loss s p * loss d p) := by
    rw [abs_mul,abs_of_pos (exp_pos _),abs_mul]
    have hr := endpoint_bound g hv r d (-t) hp
    rw [abs_neg] at hr
    have hl := endpoint_bound g hv l s t hp
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hl hr (abs_nonneg _) ((abs_nonneg _).trans hl)) (exp_pos _).le)
    have a₁ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (absorb v hc hp) (sq_nonneg (1+|t|)))
      (mul_nonneg (loss_nn s hp) (loss_nn d hp))
    unfold bulk
    convert a₁ using 1 <;> simp only [p,div_eq_mul_inv,← inv_pow] <;> ring
  unfold value
  dsimp only
  rw [if_neg hp.ne']
  cases e with
  | transverse i j =>
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ordered_spatial_projector_bound i j _)).trans
      (h none none)
  | coulomb l r => exact h (some l) (some r)

def count (s d : Bool) : ℕ := s.toNat + d.toNat

theorem open_envelope (e : CTPhoton) (hv : 0<v) (hc : c<2*a)
    (s d : Bool) (q : OSFourSpace) :
    |e.value g a s d q| ≤ price v a c ^ 2 * ctEnvelope (count s d) c q := by
  rcases (norm_nonneg (orderedPhotonChart q).2).eq_or_lt with hp|hp
  · simp only [value,if_pos hp.symm,abs_zero]
    exact mul_nonneg (sq_nonneg _) (ct_envelope_nonneg _ _ _)
  have e₁ (p : ℝ) : loss s p * loss d p = (p⁻¹)^(count s d) := by
    cases s <;> cases d <;> simp [loss,count,sq]
  refine (e.raw_bound g hv hc s d q hp).trans ?_
  rw [e₁]
  simp only [ctEnvelope,ctEnvelopeAt,bulk,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem side_bound (v a : ℝ) (hc' : 0<c)
    {δ : ℝ} (hδ : 0<δ) (s : Bool) (q : OSFourSpace) (hp : 0<‖(orderedPhotonChart q).2‖)
    (i : Bool) (hi : i = true → s = false ∨ δ ≤ ‖(orderedPhotonChart q).2‖) :
    let y := orderedPhotonChart q
    let p := ‖y.2‖
    bulk v a c y.1 p * loss s p ^ 2 ≤
      if i then price v a c ^ 2 * (1+(δ⁻¹)^2) else price v a c ^ 2 * ctEnvelope 2 c q := by
  intro y p
  have h (p : ℝ) : loss s p ^ 2 ≤ 1+(p⁻¹)^2 := by
    cases s <;> simp [loss]
    positivity
  unfold bulk
  cases i with
  | false =>
    rw [if_neg (by decide : false ≠ true)]
    unfold ctEnvelope ctEnvelopeAt
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left (h p) (by positivity)
  | true =>
    rw [if_pos rfl]
    refine mul_le_mul ?_ ?_ (sq_nonneg _) (sq_nonneg _)
    · refine mul_le_of_le_one_right (sq_nonneg _) ((div_le_one (by positivity)).mpr ?_)
      refine (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc'.le hp.le))).trans ?_
      nlinarith [abs_nonneg y.1]
    · rcases hi rfl with rfl|hd
      · simp [loss,sq_nonneg]
      · exact (h p).trans (add_le_add_left (pow_le_pow_left₀ (by positivity : 0≤p⁻¹)
          (inv_anti₀ hδ hd) 2) _)

theorem packet_input {E : Type} (line : E → CTPhoton) (hv : 0<v) (ha : 0<a) :
    CTPacketInput (fun i => (line i).value g a) := by
  refine ⟨fun i => (line i).measurable g a,fun δ hδ => ?_⟩
  let M := price v a a ^ 2
  let W := fun q => M * ctEnvelope 2 a q
  let K := M*(1+(δ⁻¹)^2)
  have hM : 0≤M := sq_nonneg _
  have hK : 0≤K := by unfold K; positivity
  have hW (q) : 0≤W q := mul_nonneg hM (ct_envelope_nonneg _ _ _)
  refine ⟨W,K,measurable_const.mul (ct_envelope_measurable _ _),
    (ct_envelope_integrable ha le_rfl).const_mul _,hW,hK,?_⟩
  intro e s d q i j hi hj
  rcases (norm_nonneg (orderedPhotonChart q).2).eq_or_lt with hp|hp
  · simp only [value,if_pos hp.symm,abs_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
    exact mul_nonneg (by split; exact hK; exact hW q) (by split; exact hK; exact hW q)
  have h := (line e).raw_bound g hv (by linarith : a < 2*a) s d q hp
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  have b₁ := side_bound v a ha hδ s q hp i hi
  have b₂ := side_bound v a ha hδ d q hp j hj
  dsimp only at b₁ b₂
  refine le_trans (le_of_eq ?_) (mul_le_mul b₁ b₂ ?_ ?_)
  · ring
  · unfold bulk; positivity
  · change 0 ≤ if i then K else W q
    split; exact hK; exact hW q

end CTPhoton
end UV.SectorPlane
