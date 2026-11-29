import UV.HeatLinkInternalDepth
import UV.HeatLinkAffineRouting

/-! The manuscript's simultaneous hard-momentum, photon-time and lapse
bound for each finite family of affine internal four-momenta. -/

noncomputable section
open MeasureTheory Real Set UV.HeatLinkGround UV.HeatLinkDeterminant
namespace UV.HeatLinkMarks

def hardInternal {G b l} (a : Fin l → InternalLine G) (K : ℝ) (z : G.Modes b) : ℝ :=
  if ∃ i, K<‖(a i).eval z‖ then 1 else 0

theorem simultaneous_internal_tail {G b} (R : Routing G b) (hR : R.Controlled) {m α d q energy c : ℝ}
    (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ)
    (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r ∈ Ioo 0 1, 0<u r)
    (hu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential d q r-energy)*u r) r)
    (h : 2*α<d-1) (hc : 0<c) (hmargin : c<2*q/(d-1))
    {l : ℕ} (a : Fin l → InternalLine G) (M : ℝ) :
    ∃ B : ℝ, 0≤B ∧ ∀ (E : Finset (Fin G.photons)) (δ : Fin G.photons → ℝ), (∀ i∈E,0≤δ i) →
    ∀ K : ℝ, 0≤K → ∀ η : ℝ, 0<η → η≤1 →
      (∫ r in Ioc (0:ℝ) 1 ∩ {r | r^α<η}, tiltedDensity b m α 0 u r *
        slicedMass R m α E δ (hardInternal a K) r) ≤
        B*(1+K)^(-M)*exp (-c*η^(-(d-1)/α))*(∏ i∈E, δ i) := by
  classical
  let n := ⌈M⌉₊
  obtain ⟨B,hB,H⟩ := internal_sliced_depth R hR hm hα hd hq u g huc hz hp hu hg h hc hmargin n
  let S := 1+∑ i, |(a i).cost|
  have hS : 0<S := by dsimp [S]; positivity
  have hbound (i : Fin l) : (a i).cost≤S := by
    have ht := Finset.single_le_sum (fun (j : Fin l) _ => abs_nonneg ((a j).cost)) (Finset.mem_univ i)
    dsimp only [S]; linarith [le_abs_self (a i).cost]
  refine ⟨B*S^n,mul_nonneg hB (pow_nonneg hS.le _),?_⟩
  intro E δ hδ K hK η hη hη₁
  have hbase : 0<1+K := by linarith
  let t := (1+K)^M/S^n
  have hpos : 0<t := div_pos (rpow_pos_of_pos hbase _) (pow_pos hS _)
  let W : G.Modes b → ℝ := fun z => t*hardInternal a K z
  have hW (z : G.Modes b) : 0≤W z := by dsimp only [W,hardInternal]; split <;> positivity
  have hWM (z : G.Modes b) : W z≤modeMoment n z.1*modeMoment n z.2 := by
    by_cases hhigh : ∃ i, K<‖(a i).eval z‖
    · obtain ⟨i,hi⟩ := hhigh
      rw [show W z=t by simp [W,hardInternal,show ∃ j,K<‖(a j).eval z‖ from ⟨i,hi⟩]]
      change (1+K)^M/S^n ≤ _
      rw [div_le_iff₀ (pow_pos hS n)]
      apply (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hK) (Nat.le_ceil M)).trans
      rw [rpow_natCast]
      have H1 := (add_le_add_left hi.le 1).trans ((internal_line_bound (a i) z).trans
        (mul_le_mul_of_nonneg_right (hbound i) (mul_nonneg (modeMoment_pos 1 z.1).le (modeMoment_pos 1 z.2).le)))
      apply (pow_le_pow_left₀ hbase.le H1 n).trans_eq
      rw [mul_pow,mul_pow,modeMoment_unit_pow,modeMoment_unit_pow]; ring
    · simp only [W,hardInternal,if_neg hhigh,mul_zero]
      exact mul_nonneg (modeMoment_pos n z.1).le (modeMoment_pos n z.2).le
  have hs (r : ℝ) : slicedMass R m α E δ W r = t*slicedMass R m α E δ (hardInternal a K) r := by
    unfold slicedMass W
    simp_rw [mul_assoc,tsum_mul_left]
  have hb := (H E δ hδ W hW hWM).2 η hη hη₁
  simp_rw [hs,mul_left_comm (tiltedDensity b m α 0 u _) t] at hb
  rw [integral_const_mul] at hb
  rw [rpow_neg hbase.le]
  apply (le_div_iff₀' hpos).mpr hb |>.trans_eq
  dsimp only [t]; rw [div_div_eq_mul_div]; ring

end UV.HeatLinkMarks
