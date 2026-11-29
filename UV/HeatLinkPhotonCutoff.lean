import UV.HeatLinkSlicedDepth

/-! Real-order hard tails for the maximum sewn photon momentum. -/

noncomputable section
open MeasureTheory Real Set UV.HeatLinkGround UV.HeatLinkDeterminant
namespace UV.HeatLinkMarks

def hardPhoton {G b} (K : ℝ) (z : Shape.Modes G b) : ℝ :=
  if ∃ i, K<‖(z.1 i:OSFourSpace)‖ then 1 else 0

private theorem photon_factor {G b} (p : Shape.PhotonModes G b) (i : Fin G.photons) (n : ℕ) :
    (1+‖(p i:OSFourSpace)‖)^n ≤ photonMoment (G := G) n p := by
  classical
  let f := fun i => (1+‖(p i:OSFourSpace)‖)^n
  have h1 (j) : 1≤f j := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hp : 1 ≤ ∏ j∈Finset.univ.erase i, f j := by
    simpa using Finset.prod_le_prod (s := Finset.univ.erase i) (f := fun _ => (1:ℝ)) (g := f)
      (fun _ _ => zero_le_one) (fun j _ => h1 j)
  change f i ≤ ∏ j, f j
  rw [←Finset.mul_prod_erase _ f (Finset.mem_univ i)]
  exact le_mul_of_one_le_right ((one_pos.trans_le (h1 i)).le) hp

theorem hard_photon_tail {G b} (R : Routing G b) {m α d q energy c : ℝ}
    (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ)
    (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r ∈ Ioo 0 1, 0<u r)
    (hu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential d q r-energy)*u r) r)
    (h : 2*α<d-1) (hc : 0<c) (hmargin : c<2*q/(d-1)) (M : ℝ) (hM : 0≤M) :
    ∃ B : ℝ, 0≤B ∧ ∀ (E : Finset (Fin G.photons)) (δ : Fin G.photons → ℝ), (∀ i∈E,0≤δ i) →
    ∀ K : ℝ, 0≤K → ∀ η : ℝ, 0<η → η≤1 →
      (∫ r in Ioc (0:ℝ) 1 ∩ {r | r^α<η}, tiltedDensity b m α 0 u r *
        slicedMass R m α E δ (hardPhoton K) r) ≤
        B*(1+K)^(-M)*exp (-c*η^(-(d-1)/α))*(∏ i∈E, δ i) := by
  classical
  let n := ⌈M⌉₊
  obtain ⟨B,hB,H⟩ := sliced_depth R hm hα hd hq u g huc hz hp hu hg h hc hmargin n
  refine ⟨B,hB,?_⟩
  intro E δ hδ K hK η hη hη₁
  let a := (1+K)^M
  have hK' : 0<1+K := by linarith
  have ha : 0<a := rpow_pos_of_pos hK' M
  let W : G.Modes b → ℝ := fun z => a*hardPhoton K z
  have hw (z : G.Modes b) : 0≤W z := by dsimp [W,hardPhoton]; split <;> positivity
  have hle (z : G.Modes b) : W z ≤ photonMoment (G := G) n z.1 := by
    by_cases hz : ∃ i, K<‖(z.1 i:OSFourSpace)‖
    · obtain ⟨i,hi⟩ := hz
      rw [show W z=a by simp [W,hardPhoton,show ∃ j,K<‖(z.1 j:OSFourSpace)‖ from ⟨i,hi⟩]]
      apply le_trans _ (photon_factor z.1 i n)
      dsimp only [a]
      apply (rpow_le_rpow hK'.le (add_le_add_left hi.le 1) hM).trans
      rw [←rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) (Nat.le_ceil M)
    · simp only [W,hardPhoton,if_neg hz,mul_zero]
      exact Finset.prod_nonneg fun _ _ => pow_nonneg (by positivity) _
  have hs (r : ℝ) : slicedMass R m α E δ W r = a*slicedMass R m α E δ (hardPhoton K) r := by
    unfold slicedMass W
    simp_rw [mul_assoc,tsum_mul_left]
  have hb := (H E δ hδ W hw hle).2 η hη hη₁
  simp_rw [hs,mul_left_comm (tiltedDensity b m α 0 u _) a] at hb
  rw [integral_const_mul] at hb
  rw [rpow_neg hK'.le]
  apply (le_div_iff₀' ha).mpr hb |>.trans_eq
  dsimp only [a]; ring

end UV.HeatLinkMarks
