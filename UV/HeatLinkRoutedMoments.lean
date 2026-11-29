import UV.HeatLinkInternalWeights

/-! Simultaneous circulation moments in a graph with routed charged anchors. -/

noncomputable section
open MeasureTheory Real Set
namespace UV.HeatLinkMarks

def modeMoment {l : ℕ} {b : NormalReciprocalBasis} (n : ℕ) (k : Fin l → NormalReciprocalLattice b) : ℝ :=
  ∏ i, (1+‖(k i:OSFourSpace)‖)^n

theorem modeMoment_pos {l b} (n : ℕ) (k : Fin l → NormalReciprocalLattice b) : 0<modeMoment n k :=
  Finset.prod_pos fun _ _ => pow_pos (by positivity) _

theorem modeMoment_add {l b} (M N : ℕ) (k : Fin l → NormalReciprocalLattice b) :
    modeMoment (M+N) k=modeMoment M k*modeMoment N k := by simp only [modeMoment,pow_add,Finset.prod_mul_distrib]

theorem modeMoment_unit_pow {l b} (n : ℕ) (k : Fin l → NormalReciprocalLattice b) :
    (modeMoment 1 k)^n=modeMoment n k := by simp only [modeMoment,pow_one,Finset.prod_pow]

/-- Finite affine photon transfers supply this size bound on the
anchor shifts. All remaining vertices retain arbitrary routed data. -/
def Routing.Controlled {G b} (R : Routing G b) :=
  ∃ T : Fin G.cycles → ℝ, (∀ i, 0≤T i) ∧ ∀ i p, (R.anchor i p).transferSize ≤ T i*modeMoment 1 p

def envelope {G b} (r : ℝ) (z : Shape.Modes G b) :=
  (∏ i, photon r (z.1 i))*(∏ i, normalPacketWeight (z.2 i))

theorem envelope_nonneg {G b} (r : ℝ) (z : Shape.Modes G b) : 0≤envelope r z :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (exp_pos _).le (sq_nonneg _))
    (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (pow_nonneg (by positivity) _))

theorem routed_cycle_weight {G b} (R : Routing G b) (hR : R.Controlled) {m : ℝ} (hm : 0<m) (M : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ : ℝ, 0<σ → σ≤1 → ∀ (r : ℝ) (z : G.Modes b),
    modeMoment M z.2*‖R.term m σ r z‖ ≤
      C*((σ^(M+6))⁻¹)^G.cycles * modeMoment ((M+6)*G.cycles) z.1 * envelope r z := by
  classical
  obtain ⟨T,hT,HT⟩ := hR
  choose K hK HK using fun i => charged_cycle_moment b hm (G.anchorOrder i) M (G.cycleOrder i)
  choose O hO HO using fun i => open_bound b hm (G.openOrder i)
  let L := M+6
  let C := (∏ i, O i)*(∏ i, K i*(T i)^L)
  have hP (p : OSFourSpace) (r : ℝ) : 0≤photon r p := div_nonneg (exp_pos _).le (sq_nonneg _)
  refine ⟨C,mul_nonneg (Finset.prod_nonneg fun i _ => hO i)
    (Finset.prod_nonneg fun i _ => mul_nonneg (hK i) (pow_nonneg (hT i) L)),?_⟩
  intro σ hσ h₁ r z
  let p := z.1
  let k := z.2
  let W := modeMoment 1 p
  have hW : 0≤W := (modeMoment_pos 1 p).le
  have hcy (i : Fin G.cycles) :
      (1+‖(k i:OSFourSpace)‖)^M*‖cycle (R.anchor i p) (R.tails i p) m σ (k i)‖ ≤
      (K i*T i^L)*(σ^L)⁻¹*W^L*normalPacketWeight (k i) := by
    apply (HK i σ hσ h₁ _ _ _).trans
    have hpos : 0≤(R.anchor i p).transferSize := by unfold Vertex.transferSize; positivity
    have h := pow_le_pow_left₀ hpos (HT i p) L
    rw [mul_pow] at h
    have hpack : 0≤normalPacketWeight (k i) := inv_nonneg.mpr (pow_nonneg (by positivity) _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (mul_nonneg (hK i)
      (inv_nonneg.mpr (pow_nonneg hσ.le L)))) hpack).trans_eq (by ring)
  have hprod := Finset.prod_le_prod (s := Finset.univ) (fun i _ =>
    mul_nonneg (pow_nonneg (by positivity : 0≤1+‖(k i:OSFourSpace)‖) M)
      (norm_nonneg (cycle (R.anchor i p) (R.tails i p) m σ (k i)))) (fun i _ => hcy i)
  have hout : ‖R.outer m σ r p‖ ≤ (∏ i, photon r (p i))*(∏ i,O i) := by
    simp only [Routing.outer,norm_mul,norm_prod,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul _ _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_nonneg fun _ _ => hP _ r)
    · apply Finset.prod_le_prod (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      intro i _
      rw [abs_of_nonneg (hP _ r)]
      exact mul_le_of_le_one_left (hP _ r) (wilson_transverse_entry_bound ..)
    · exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (HO i σ hσ ..).trans
        (mul_le_of_le_one_right (hO i) (pow_le_one₀ hσ.le h₁)))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hprod
  have h := mul_le_mul hout hprod (mul_nonneg (modeMoment_pos M k).le (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    (mul_nonneg (Finset.prod_nonneg fun _ _ => hP _ r) (Finset.prod_nonneg fun i _ => hO i))
  have he : (W^L)^G.cycles=modeMoment ((M+6)*G.cycles) p := by rw [←pow_mul]; exact modeMoment_unit_pow _ p
  rw [he] at h
  simp only [Routing.term,wilsonJointFactors,norm_mul,norm_prod,C,Finset.prod_mul_distrib,envelope]
  change (∏ i, (1+‖(k i:OSFourSpace)‖)^M)*_ ≤ _
  dsimp only [k,p,L] at h ⊢
  exact (Eq.trans_le (by ring) h).trans_eq (by ring)

end UV.HeatLinkMarks
