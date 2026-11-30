import UV.ThermalPairModes

/-! Volume-uniform estimates for the actual equal-position canonical
anticommutator and spin-one pair current on cubic spatial tori. -/

noncomputable section
namespace UV.ThermalPair
open Real Set UV.SectorPlane ContinuousLinearMap
open scoped ComplexInnerProductSpace

private theorem cube_momentum_norm {L : ℝ} (hL : 0 < L) (n : OrderedHopWinding) :
    ‖orderedTorusMomentum (fun _ => 2*π/L) n‖ =
      L⁻¹ * ‖orderedTorusMomentum (fun _ => 2*π) n‖ := by
  have eq : orderedTorusMomentum (fun _ => 2*π/L) n =
      L⁻¹ • orderedTorusMomentum (fun _ => 2*π) n := by
    ext j
    change 2*π/L*(n j:ℝ) = L⁻¹*(2*π*(n j:ℝ))
    ring
  rw [eq,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hL).le]

private theorem inverse_width {t : ℝ} (ht : 0 < t) : t^(-(3:ℝ)/2) = ((sqrt t)^3)⁻¹ := by
  rw [show -(3:ℝ)/2 = -((1/2:ℝ)*(3:ℕ)) by norm_num, rpow_neg ht.le,
    rpow_mul_natCast ht.le,←sqrt_eq_rpow]

/-- For all L≥L₀ and all 0<t≤T, the normalized sum over the full matter
lattice, including k=0, is at most C t⁻³ᐟ². Both the side length and
the heat lapse vary with the same C. -/
theorem cubic_car_heat_sum {L₀ T : ℝ} (hL₀ : 0 < L₀) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L t : ℝ}, L₀ ≤ L → 0 < t → t ≤ T →
      let f := fun n : OrderedHopWinding => exp (-(2*t)*‖orderedTorusMomentum (fun _ => 2*π/L) n‖^2)
      Summable f ∧ (∑' n, f n)/L^3 ≤ C*t^(-(3:ℝ)/2) := by
  let R := L₀/(sqrt T)
  have hp : 0 < R := div_pos hL₀ (sqrt_pos.mpr hT)
  let a := 2/R^2
  have ha : 0 < a := div_pos (by norm_num) (sq_pos_of_pos hp)
  obtain ⟨B,hB,budget⟩ := ordered_torus_gaussian_shift (δ := fun _ => 2*π) (fun _ => by positivity) ha
  refine ⟨(B+1)/R^3,div_pos (by linarith) (pow_pos hp _),?_⟩
  intro L t hL ht htT f
  have hLp := hL₀.trans_le hL
  have hh := sqrt_pos.mpr ht
  let q := R*sqrt t/L
  have hq : 0 < q := div_pos (mul_pos hp hh) hLp
  have hq1 : q ≤ 1 := by
    apply (div_le_one hLp).mpr
    calc
      R*sqrt t ≤ R*sqrt T := mul_le_mul_of_nonneg_left (sqrt_le_sqrt htT) hp.le
      _ = L₀ := div_mul_cancel₀ _ (sqrt_pos.mpr hT).ne'
      _ ≤ L := hL
  obtain ⟨hs,upper⟩ := budget (q^2) (sq_pos_of_pos hq) (pow_le_one₀ hq.le hq1) 0
  simp only [add_zero,sqrt_sq hq.le] at hs upper
  have scale : a*q^2 = 2*t/L^2 := by
    calc
      _ = (2/R^2)*(R^2*(sqrt t)^2/L^2) := by dsimp only [a,q]; ring
      _ = _ := by rw [sq_sqrt ht.le]; field_simp
  have eq (n : OrderedHopWinding) :
      f n = exp (-(a*q^2)*‖orderedTorusMomentum (fun _ => 2*π) n‖^2) := by
    dsimp only [f]
    rw [cube_momentum_norm hLp,scale]
    congr 1
    ring
  have fe := funext eq
  rw [fe]
  refine ⟨hs,(div_le_div_of_nonneg_right upper (pow_nonneg hLp.le 3)).trans ?_⟩
  rw [inverse_width ht]
  calc
    B*q⁻¹^3/L^3 = (B/R^3)*((sqrt t)^3)⁻¹ := by dsimp [q]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (pow_nonneg hp.le 3))
      (inv_nonneg.mpr (pow_nonneg hh.le _))

/-- Uniform bound for the squared norm of the full Hermitian current, for
every unit direction and all smeared fields with the cubic heat CAR.
Here t=κr, d=2π/L and V=L³ exactly. -/
theorem cubic_car_current_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {L₀ T : ℝ} (hL₀ : 0 < L₀) (hT : 0 < T) :
    ∃ D : ℝ, 0 < D ∧ ∀ {L κ r : ℝ}, L₀ ≤ L → 0 < κ*r → κ*r ≤ T →
      ∀ u : UnitVector ChargeSpatialMomentum, ∀ B F : Fin 2 → H →L[ℂ] H,
      (∀ a, (B a).adjoint.comp (B a)+(B a).comp (B a).adjoint =
        (heatCAR (2*π/L) (L^3) κ r:ℂ) • ContinuousLinearMap.id ℂ H) →
      (∀ a, (F a).adjoint.comp (F a)+(F a).comp (F a).adjoint =
        (heatCAR (2*π/L) (L^3) κ r:ℂ) • ContinuousLinearMap.id ℂ H) →
      let J := pairCreation u B F
      ‖J+J.adjoint‖^2 ≤ D/(κ*r)^3 := by
  obtain ⟨C,hC,heat⟩ := cubic_car_heat_sum hL₀ hT
  refine ⟨32*C^2,by positivity,?_⟩
  intro L κ r hL ht htT u B F hB hF J
  let s := heatCAR (2*π/L) (L^3) κ r
  have hs : 0 ≤ s := div_nonneg (tsum_nonneg fun _ => (exp_pos _).le) (pow_nonneg (hL₀.le.trans hL) _)
  have hcap : s ≤ C*(κ*r)^(-(3:ℝ)/2) := by
    simpa only [s,heatCAR,mul_assoc (2:ℝ) κ r] using (heat hL ht htT).2
  apply (current_norm u B F hs hB hF).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hcap 2) (by norm_num : 0≤(32:ℝ))).trans_eq
  rw [mul_pow,←rpow_mul_natCast ht.le,show (-(3:ℝ)/2)*(2:ℕ) = -(3:ℝ) by norm_num,
    rpow_neg ht.le]
  norm_num [div_eq_mul_inv,Real.rpow_ofNat,mul_assoc]

end UV.ThermalPair
