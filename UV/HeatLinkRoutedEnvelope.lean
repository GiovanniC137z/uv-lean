import UV.HeatLinkRoutedMoments

/-! Summing the common positive lattice envelope and extracting the
independent proper-time gains in the presence of charged moments. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
namespace UV.HeatLinkMarks

theorem envelope_sampling (G : Shape) (b : NormalReciprocalBasis) :
    ∃ K : ℝ, 0≤K ∧ ∀ r : ℝ, 0<r → r≤1 →
      Summable (envelope (G := G) (b := b) r) ∧
      (∑' z : G.Modes b, envelope r z) ≤ K*((r^2)⁻¹)^G.photons := by
  obtain ⟨P,hP,HP⟩ := photon_all b
  obtain ⟨D,hD,HD⟩ := normal_lattice_packet_weight_shifts b
  have hm : Measurable normalPacketWeight := by unfold normalPacketWeight; fun_prop
  have hpack := HD 0
  simp only [add_zero] at hpack
  let f := fun k : NormalReciprocalLattice b => normalPacketWeight k
  have hf : Integrable f count := (integrable_map_measure hm.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hpack.1
  have hfi : (∫ k,f k ∂count) ≤ D := (integral_map measurable_subtype_coe.aemeasurable hm.aestronglyMeasurable).symm.trans_le hpack.2
  have hfp (k) : 0≤f k := inv_nonneg.mpr (pow_nonneg (by positivity) _)
  refine ⟨P^G.photons*D^G.cycles,mul_nonneg (pow_nonneg hP _) (pow_nonneg hD _),?_⟩
  intro r hr h1
  obtain ⟨hs,hb⟩ := HP r hr
  rw [min_eq_left h1] at hb
  let g := fun k : NormalReciprocalLattice b => photon r k
  have hgp (k) : 0≤g k := div_nonneg (exp_pos _).le (sq_nonneg _)
  have he := (Integrable.fintype_prod (ι := Fin G.photons) (fun _ => hs)).mul_prod
    (Integrable.fintype_prod (ι := Fin G.cycles) (fun _ => hf))
  have hi : Integrable (envelope (G := G) (b := b) r) count := by
    simpa only [pi_count_eq,prod_count_eq] using he
  have hn : ∀ z : G.Modes b, ‖envelope r z‖=envelope r z := fun z => Real.norm_of_nonneg (envelope_nonneg r z)
  obtain hreal := integrable_count_iff.mp hi
  simp_rw [hn] at hreal
  refine ⟨hreal,?_⟩
  have eqn := integral_countable' hi
  simp only [measureReal_def,count_singleton,ENNReal.toReal_one,one_smul] at eqn
  rw [←eqn,←prod_count_eq]
  change (∫ z : G.Modes b, (∏ i,g (z.1 i))*(∏ i,f (z.2 i)) ∂count.prod count) ≤ _
  rw [integral_prod_mul (fun p : G.PhotonModes b => ∏ i,g (p i))
    (fun k : Fin G.cycles → NormalReciprocalLattice b => ∏ i,f (k i))]
  have eg : (∫ p : G.PhotonModes b, ∏ i,g (p i) ∂count) = ∏ _ : Fin G.photons, ∫ k,g k ∂count := by
    rw [←pi_count_eq]; exact integral_fintype_prod_eq_prod ..
  have ef : (∫ p : Fin G.cycles → NormalReciprocalLattice b, ∏ i,f (p i) ∂count) = ∏ _ : Fin G.cycles, ∫ k,f k ∂count := by
    rw [←pi_count_eq]; exact integral_fintype_prod_eq_prod ..
  rw [eg,ef]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_le_mul (pow_le_pow_left₀ (integral_nonneg hgp) hb _) (pow_le_pow_left₀ (integral_nonneg hfp) hfi _)
    (pow_nonneg (integral_nonneg hfp) _) (pow_nonneg (mul_nonneg hP (inv_nonneg.mpr (sq_nonneg _))) _)).trans_eq (by rw [mul_pow]; ring)

theorem all_momentum_majorant {G b} (R : Routing G b) (hR : R.Controlled) {m : ℝ} (hm : 0<m) (M : ℕ) :
    let L := M+6
    let J := M+L*G.cycles+2
    ∃ C : ℝ, 0≤C ∧ ∀ (σ r : ℝ), 0<σ → σ≤1 → 0<r → r≤1 →
      ∀ (E : Finset (Fin G.photons)) (δ : Fin G.photons → ℝ), (∀ i∈E, 0≤δ i) →
      ∀ z : G.Modes b, (modeMoment M z.1*modeMoment M z.2)*restrictedMass R m σ r E δ z ≤
        (C*(∏ i∈E,δ i)*((σ^L)⁻¹)^G.cycles*((r^J)⁻¹)^G.photons) * envelope (r/2) z := by
  intro L J
  let A := L*G.cycles
  obtain ⟨K,hK,H⟩ := routed_cycle_weight R hR hm M
  let V := exp 1*(J.factorial:ℝ)
  have hV : 0≤V := by dsimp [V]; positivity
  refine ⟨K*V^G.photons,mul_nonneg hK (pow_nonneg hV _),?_⟩
  intro σ r hσ h₁ hr hr₁ E δ hδ z
  let D := ∏ i∈E, δ i
  let T := D*(V/r^J)^G.photons
  have hT : 0≤T := mul_nonneg (Finset.prod_nonneg hδ) (pow_nonneg (div_nonneg hV (pow_nonneg hr.le _)) _)
  have ht : modeMoment (M+A) z.1*restrictedMass R m σ r E δ z ≤ T*‖R.term m σ (r/2) z‖ :=
    joint_photon_bound R m σ hr hr₁ E δ hδ (M+A) z
  rw [modeMoment_add] at ht
  have hb := H σ hσ h₁ (r/2) z
  apply le_of_mul_le_mul_left (a := modeMoment A z.1) _ (modeMoment_pos A z.1)
  calc
    _ = modeMoment M z.2*((modeMoment M z.1*modeMoment A z.1)*restrictedMass R m σ r E δ z) := by ring
    _ ≤ modeMoment M z.2*(T*‖R.term m σ (r/2) z‖) := mul_le_mul_of_nonneg_left ht (modeMoment_pos M z.2).le
    _ = T*(modeMoment M z.2*‖R.term m σ (r/2) z‖) := by ring
    _ ≤ T*(K*((σ^L)⁻¹)^G.cycles * modeMoment A z.1 * envelope (r/2) z) := mul_le_mul_of_nonneg_left hb hT
    _ = _ := by dsimp only [T,D]; rw [div_eq_mul_inv,mul_pow]; ring

end UV.HeatLinkMarks
