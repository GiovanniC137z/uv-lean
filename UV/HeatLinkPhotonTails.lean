import UV.HeatLinkPhotonTimes

/-! Simultaneous photon-time windows, photon-momentum tails and a common
charged-lapse cutoff for the absolute routed graph. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set UV.HeatLinkGround UV.HeatLinkDeterminant
namespace UV.HeatLinkMarks

/-- The series allows any nonnegative mode selector dominated by a
polynomial photon moment. The constant is independent of the routing,
window sizes and selector. -/
theorem weighted_photon_sum {G b} {m α : ℝ} (hm : 0<m) (hα : 0<α) (M : ℕ) :
    ∃ C N : ℝ, 0≤C ∧ 0≤N ∧ ∀ (R : Routing G b) (r : ℝ), r∈Ioc (0:ℝ) 1 →
    ∀ (E : Finset (Fin G.photons)) (δ : Fin G.photons → ℝ), (∀ i∈E, 0≤δ i) →
    ∀ (W : G.Modes b → ℝ), (∀ z, 0≤W z) → (∀ z, W z≤photonMoment (G := G) M z.1) →
    let F := fun z => W z*restrictedMass R m (sqrt (r^α)) r E δ z
    Summable F ∧ (∑' z, F z) ≤ (C*(∏ i∈E, δ i))*exp (-N*log r) := by
  obtain ⟨K,hK,H⟩ := routed_graph_absolute b hm G
  let A := exp 1*((M+2).factorial:ℝ)
  let N : ℝ := 2*α*G.cycles+((M:ℝ)+4)*G.photons
  refine ⟨K*(4*A)^G.photons,N,by dsimp [A]; positivity,by dsimp [N]; positivity,?_⟩
  intro R r hr E δ hδ W hW hWM F
  let D := ∏ i∈E, δ i
  let σ := sqrt (r^α)
  let L := D*(A/r^(M+2))^G.photons
  have hD : 0≤D := Finset.prod_nonneg hδ
  have hσ : 0<σ := sqrt_pos.mpr (rpow_pos_of_pos hr.1 _)
  have hσ₁ : σ≤1 := sqrt_le_one.mpr (rpow_le_one hr.1.le hr.2 hα.le)
  have hhalf : 0<r/2 := half_pos hr.1
  have hhalf₁ : r/2≤1 := by linarith [hr.2]
  have hL : 0≤L := mul_nonneg hD (pow_nonneg (div_nonneg (by dsimp [A]; positivity) (pow_nonneg hr.1.le _)) _)
  have hpos (z) : 0≤restrictedMass R m σ r E δ z := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg
    (fun i hi => (window_bounds (hδ i hi) _).1))
  have hpt (z) : F z ≤ L*‖R.term m σ (r/2) z‖ :=
    (mul_le_mul_of_nonneg_right (hWM z) (hpos z)).trans (joint_photon_bound R m σ hr.1 hr.2 E δ hδ M z)
  obtain ⟨hs,hb⟩ := H R σ (r/2) hσ hhalf
  have hsum := Summable.mul_left L hs
  have hf := hsum.of_nonneg_of_le (fun z => mul_nonneg (hW z) (hpos z)) hpt
  refine ⟨hf,(hf.tsum_le_tsum hpt hsum).trans ?_⟩
  rw [tsum_mul_left]
  rw [min_eq_left hσ₁,min_eq_left hhalf₁] at hb
  have hs4 : σ^4=(r^α)^2 := by
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul]; simp [σ,(rpow_pos_of_pos hr.1 α).le]
  have hbase : (A/r^(M+2))*((r/2)^2)⁻¹ = (4*A)*(r^(M+4))⁻¹ := by
    rw [show M+4=(M+2)+2 by omega,pow_add]; ring
  have he : ((σ^4)⁻¹)^G.cycles*((r^(M+4))⁻¹)^G.photons = exp (-N*log r) := by
    rw [hs4,rpow_def_of_pos hr.1,←exp_nat_mul,←exp_neg,←exp_nat_mul,
      show r^(M+4)=exp ((↑(M+4):ℝ)*log r) by rw [exp_nat_mul,exp_log hr.1],←exp_neg,←exp_nat_mul,←exp_add]
    congr 1
    dsimp [N]; push_cast; ring
  apply (mul_le_mul_of_nonneg_left hb hL).trans
  calc
    _ ≤ L*(K*1*((σ^4)⁻¹)^G.cycles*(((r/2)^2)⁻¹)^G.photons) := by
      gcongr; exact pow_le_one₀ hσ.le hσ₁
    _ = (K*(4*A)^G.photons*D)*exp (-N*log r) := by
      rw [←he]; dsimp only [L]
      rw [show D*(A/r^(M+2))^G.photons*(K*1*((σ^4)⁻¹)^G.cycles*(((r/2)^2)⁻¹)^G.photons)=
        K*D*((σ^4)⁻¹)^G.cycles*((A/r^(M+2))*((r/2)^2)⁻¹)^G.photons by rw [mul_pow];ring,
        hbase,mul_pow]; ring

end UV.HeatLinkMarks
