import UV.HeatLinkRoutedEnvelope

/-! Shared-depth absolute moment estimates for charged circulations
and photons at the same time. -/

noncomputable section
open MeasureTheory Real Set UV.HeatLinkGround UV.HeatLinkDeterminant
namespace UV.HeatLinkMarks

private theorem inverse_power {r : ℝ} (hr : 0<r) (a n : ℕ) :
    ((r^a)⁻¹)^n=exp (-(a*n:ℝ)*log r) := by
  rw [show r^a=exp ((a:ℝ)*log r) by rw [exp_nat_mul,exp_log hr],←exp_neg,←exp_nat_mul]
  congr 1; ring

theorem internal_fixed_sum {G b} (R : Routing G b) (hR : R.Controlled) {m α : ℝ}
    (hm : 0<m) (hα : 0<α) (M : ℕ) :
    ∃ C N : ℝ, 0≤C ∧ 0≤N ∧ ∀ r : ℝ, r∈Ioc (0:ℝ) 1 →
    ∀ (E : Finset (Fin G.photons)) (δ : Fin G.photons → ℝ), (∀ i∈E, 0≤δ i) →
    ∀ (W : G.Modes b → ℝ), (∀ z, 0≤W z) → (∀ z, W z≤modeMoment M z.1*modeMoment M z.2) →
    let F := fun z => W z*restrictedMass R m (sqrt (r^α)) r E δ z
    Summable F ∧ (∑' z, F z) ≤ (C*(∏ i∈E, δ i))*exp (-N*log r) := by
  let L := M+6
  let J := M+L*G.cycles+2
  let N : ℝ := α/2*L*G.cycles+(J+2:ℝ)*G.photons
  obtain ⟨K,hK,H⟩ := all_momentum_majorant R hR hm M
  obtain ⟨B,hB,HB⟩ := envelope_sampling G b
  refine ⟨K*B*4^G.photons,N,by positivity,by dsimp [N]; positivity,?_⟩
  intro r hr E δ hδ W hW hWM F
  let σ := sqrt (r^α)
  have hrp := rpow_pos_of_pos hr.1 α
  have hσ : 0<σ := sqrt_pos.mpr hrp
  have hσ₁ : σ≤1 := sqrt_le_one.mpr (rpow_le_one hr.1.le hr.2 hα.le)
  let D := ∏ i∈E, δ i
  have hD : 0≤D := Finset.prod_nonneg hδ
  let T := K*D*((σ^L)⁻¹)^G.cycles*((r^J)⁻¹)^G.photons
  have hT : 0≤T := by dsimp only [T]; have := hr.1; positivity
  have hpos (z) : 0≤restrictedMass R m σ r E δ z := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg
    (fun i hi => (window_bounds (hδ i hi) _).1))
  have hpt (z) : F z ≤ T*envelope (r/2) z := (mul_le_mul_of_nonneg_right (hWM z) (hpos z)).trans
    (H σ r hσ hσ₁ hr.1 hr.2 E δ hδ z)
  obtain ⟨hs,hb⟩ := HB (r/2) (half_pos hr.1) (by linarith [hr.2])
  have hsum := Summable.mul_left T hs
  have hf := hsum.of_nonneg_of_le (fun z => mul_nonneg (hW z) (hpos z)) hpt
  refine ⟨hf,(hf.tsum_le_tsum hpt hsum).trans ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left hb hT).trans_eq
  have hlog : log σ=α/2*log r := by
    dsimp only [σ]
    rw [sqrt_eq_rpow,rpow_def_of_pos hrp,log_exp,rpow_def_of_pos hr.1,log_exp]; ring
  have hhalf : ((r/2)^2)⁻¹=4*(r^2)⁻¹ := by ring
  dsimp only [T]
  rw [hhalf,mul_pow,inverse_power hσ,inverse_power hr.1,inverse_power hr.1,hlog]
  have he : exp (-((L:ℝ)*G.cycles)*(α/2*log r)) * exp (-((J:ℝ)*G.photons)*log r) *
      exp (-(2*(G.photons:ℝ))*log r)=exp (-N*log r) := by
    rw [←exp_add,←exp_add]; congr 1; dsimp only [N]; ring
  rw [←he]
  push_cast; dsimp only [D]; ring

theorem internal_sliced_depth {G b} (R : Routing G b) (hR : R.Controlled) {m α d q energy c : ℝ}
    (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ)
    (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r ∈ Ioo 0 1, 0<u r)
    (hu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential d q r-energy)*u r) r)
    (h : 2*α<d-1) (hc : 0<c) (hmargin : c<2*q/(d-1)) (M : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ (E : Finset (Fin G.photons)) (δ : Fin G.photons → ℝ), (∀ i∈E,0≤δ i) →
    ∀ (W : G.Modes b → ℝ), (∀ z, 0≤W z) → (∀ z, W z≤modeMoment M z.1*modeMoment M z.2) →
    let F := fun r => tiltedDensity b m α 0 u r * slicedMass R m α E δ W r
    IntegrableOn F (Ioc 0 1) ∧ ∀ η : ℝ, 0<η → η≤1 →
      (∫ r in Ioc (0:ℝ) 1 ∩ {r | r^α<η}, F r) ≤ B*exp (-c*η^(-(d-1)/α))*(∏ i∈E, δ i) :=
  depth_from_sum R hm hα hd hq u g huc hz hp hu hg h hc hmargin _ (internal_fixed_sum R hR hm hα M)

end UV.HeatLinkMarks
