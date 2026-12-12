import UV.MeasuredFinishBand
import UV.PhotonLogDepthRings

/-! Bare ring in the mass representation, and the order-two
coefficient from the prescribed canonical vacuum matrix elements. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real Filter PhotonRings
open scoped Topology ComplexConjugate

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def hsWord (a b : Ω→ℝ) (K : Ω→ℂ) (X : ℝ) (p : Ω) :=
  (↑(√((X+a p)⁻¹)):ℂ) * K p * (↑(√((X+b p)⁻¹)):ℂ)

/-- Ω indexes the two spectral coordinates jointly, with both atoms
and the charged continuum included. The Hilbert-Schmidt square is
the integral of the squared kernel on this representation. -/
theorem rotated_ring (a b : Ω→ℝ) (K : Ω→ℂ)
    (ma : Measurable a) (mb : Measurable b) (mk : Measurable K)
    (hp : ∀ᵐ p ∂μ,0≤a p ∧ 0≤b p) (hi : Integrable (fun p => ‖K p‖^2) μ)
    (hn : ¬ K =ᵐ[μ] 0) :
    Tendsto (fun X => X^2*(∫ p,‖hsWord a b K X p‖^2 ∂μ))
       atTop (𝓝 (∫ p,‖K p‖^2 ∂μ)) ∧ 0<(∫ p,‖K p‖^2 ∂μ) := by
  have e (p : Ω) (hs : 0≤a p ∧ 0≤b p) (X : ℝ) (hx : 0<X) :
      X^2*‖hsWord a b K X p‖^2 = X/(X+a p)*(X/(X+b p))*‖K p‖^2 := by
    obtain ⟨h₁,h₂⟩ := hs
    simp only [hsWord,norm_mul,Complex.norm_real,norm_eq_abs,mul_pow,sq_abs]
    rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]; ring
  constructor
  · simp_rw [←integral_const_mul]
    apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖K p‖^2)
    · exact Eventually.of_forall fun _ =>
        (by unfold hsWord; fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with X hx
      filter_upwards [hp] with p hs
      rw [e p hs X hx,norm_eq_abs,abs_of_nonneg (by have := hs.1; have := hs.2; positivity)]
      have le (t : ℝ) (ht : 0≤t) : X/(X+t)≤1 := (div_le_one (by positivity)).mpr
        (le_add_of_nonneg_right ht)
      exact mul_le_of_le_one_left (sq_nonneg _)
        (mul_le_one₀ (le _ hs.1) (by have := hs.2; positivity) (le _ hs.2))
    · exact hi
    · have h (t : ℝ) : Tendsto (fun X : ℝ => X/(X+t)) atTop (𝓝 1) := by
        have hl := ((tendsto_const_nhds (x:=t)).div_atTop (tendsto_id (α:=ℝ))).const_add 1
        have hh := hl.inv₀ (by norm_num)
        simp only [add_zero,inv_one] at hh
        refine hh.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with X hx
        rw [id_eq,←div_self hx.ne',←add_div,inv_div]
      filter_upwards [hp] with p hs
      have ht := ((h (a p)).mul (h (b p))).mul_const (‖K p‖^2)
      rw [one_mul,one_mul] at ht
      exact ht.congr' ((eventually_gt_atTop 0).mono fun X hx => (e p hs X hx).symm)
  · by_contra! bad
    have z := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg ‖K p‖) hi).mp
      (le_antisymm bad (integral_nonneg fun _ => sq_nonneg _))
    apply hn
    filter_upwards [z] with p h
    simpa using h

theorem normalized_kernel (s r N : ℝ) (u v : ℂ) :
    let J := (s:ℂ)*u*conj v / N-u*conj ((r:ℂ)*v)/N
    (s:ℂ)*J-J*r= ((s:ℂ)-r)^2*u*conj v/N := by
  simp [map_mul]
  ring

theorem null_cut {K : Ω→ℂ} (s r : Ω→ℝ) (hp : ∀ᵐ x ∂μ,0<s x ∧ 0<r x)
    (hi : Integrable (fun x => ‖K x‖^2/(s x*r x)) μ) (hn : ¬ K =ᵐ[μ] 0)
    (S : ℝ) :
    let I := ∫ x,‖K x‖^2/(s x*r x) ∂μ
    (∫ x,(1/2)*‖K x‖^2*(S^2/(4*s x*r x))*(1/(16*π^2)) ∂μ) = S^2/(128*π^2)*I ∧
    0<I := by
  intro I
  constructor
  · unfold I
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  · have h : 0 ≤ᵐ[μ] fun x => ‖K x‖^2/(s x*r x) := hp.mono fun x hx => by
      obtain ⟨a,b⟩ := hx; dsimp; positivity
    by_contra! bad
    have z := (integral_eq_zero_iff_of_nonneg_ae h hi).mp
      (le_antisymm bad (integral_nonneg_of_ae h))
    apply hn
    filter_upwards [z,hp] with x hx ht
    have a := ht.1
    have b := ht.2
    simpa [div_eq_zero_iff,a.ne',b.ne'] using hx
end

/-- The transverse contact has two polarizations and the negative
second-order exchange has the same two lines and matrix element.
Perform their sum before the spectral and momentum integrals. -/
theorem dipole_energy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r h : Ω→ℝ)
    (ρ : ℝ→ℝ) (a e : ℝ) (ha : 0≤a) :
    let w := fun k s => √(r k^2+s)
    (∫ k, h k^2 * (∫ s in Ioi a,
       (e^2/2 * ((s+r k^2)*ρ s/(2*w k s)/w k s^2) +
       2*(e^2/2-e^2*r k/(2*(w k s+r k)))*(s*ρ s/(2*w k s^3)))) ∂μ) =
    e^2/4 * (∫ k,h k^2 * (∫ s in Ioi a,ρ s*
       (1/w k s + 2*s/(w k s^2*(w k s+r k)))) ∂μ) := by
  intro w
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  rw [mul_left_comm (e^2/4)]
  congr 1
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have ps : 0<s := ha.trans_lt hs
  have pw : 0<w k s := sqrt_pos.mpr (by positivity)
  have w2 : w k s^2=r k^2+s := sq_sqrt (by positivity)
  have wr : 0<w k s+r k := by nlinarith
  dsimp only
  rw [show s+r k^2=w k s^2 by linarith]
  field_simp
  ring

end UV.MeasuredFinish
