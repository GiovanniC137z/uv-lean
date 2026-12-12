import UV.ContinueCarrierCycleCoordinates

/-! Uniform bounds in all original charged momenta. The Schwartz weight is
taken in the actual spatial transfers. The integrability argument works
on any finite measure of ordered times and for time-dependent packets. -/

noncomputable section
open MeasureTheory Set UV.SectorPlane
open scoped ENNReal

namespace UV.FermionWick
variable {V T : Type*} [NormedAddCommGroup V] [MeasurableSpace T] {ν : Type} [Fintype ν]

def onShellRims (diamond : Plane V) (σ : Equiv.Perm ν) (bands : ν→Bool)
    (m ℓ : ℝ) (N : ℕ) (p : ν→Spatial) : ℂ :=
  ∏ i, seaRimMark diamond (signedRim diamond (bands i)) (bands (σ.symm i) != bands i)
    m ℓ N (p (σ.symm i)) (p i)

def packetOrder (σ : Equiv.Perm ν) (N : ℕ) : ℕ :=
  2*N*Fintype.card (Cycle σ) + 2*N*Fintype.card ν

theorem onShellRims_bound (diamond : Plane V) (σ : Equiv.Perm ν) (bands : ν→Bool)
    (t : ν→ℝ) (ord : ∀i, if bands i then t i<t (σ i) else t (σ i)<t i)
    {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p : ν→Spatial,
      ‖onShellRims diamond σ bands m ℓ N p‖ ≤ A * (1+‖transfers σ p‖)^(packetOrder σ N) *
        ∏ i, arcWeight N (routed σ p i) := by
  classical
  obtain ⟨C,hC,hb⟩ := relativeMom_bound σ
  let B := fun c : Cycle σ => (5+ℓ⁻¹)*(1+m+2*Fintype.card (CycleVertex σ c)*C)
  let A := fun c : Cycle σ => ((1+ℓ*(2*m))^Fintype.card (CycleVertex σ c) * (B c)^2)^N
  have hA (c : Cycle σ) : 0 ≤ A c := by unfold A; positivity
  refine ⟨∏ c, A c,Finset.prod_nonneg (fun c _ => hA c),fun p => ?_⟩
  let P := 1+‖transfers σ p‖
  let k := fun c : Cycle σ => p c.out
  have heq : onShellRims diamond σ bands m ℓ N p =
      ∏ c, rimOnCycle diamond σ bands c (relativeMom σ p) m ℓ N (k c) := by
    rw [rimProduct_vertices]
    simp only [onShellRims,relativeMom,k,add_sub_cancel]
  have hsingle (c : Cycle σ) :
      ‖rimOnCycle diamond σ bands c (relativeMom σ p) m ℓ N (k c)‖ ≤
      A c * P^(2*N) * arcWeight N (k c) := by
    have ho (i : CycleVertex σ c) :
        if bands i.val then t i.val < t ((cycleStep σ c i).val) else
          t ((cycleStep σ c i).val) < t i.val := ord i.val
    rw [rimOnCycle,sea_complex_loop_readout_norm _ _ _ _ _ hm hℓ]
    apply (sea_classical_loop_budget _ _ _ ho _ hm hℓ N (k c)).trans
    let d := fun i : CycleVertex σ c => relativeMom σ p i.val
    have hcost : seaLoopRoutingCost m ℓ d ≤ B c * P := by
      have hs := Finset.sum_le_sum (s:=Finset.univ) (fun (i : CycleVertex σ c) _ => hb p i.val)
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
      unfold seaLoopRoutingCost B P
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [d]
      linarith [mul_nonneg hm.le (norm_nonneg (transfers σ p)),
        norm_nonneg (transfers σ p),mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (CycleVertex σ c))) hC]
    have hpos : 0 ≤ seaLoopRoutingCost m ℓ d := by unfold seaLoopRoutingCost; positivity
    calc
      _ ≤ ((1+ℓ*(2*m))^Fintype.card (CycleVertex σ c) * (B c * P)^2)^N /
          (1+‖k c‖)^(2*N) := by gcongr
      _ = _ := by
        rw [mul_pow (B c),← mul_assoc,mul_pow,← pow_mul,div_eq_mul_inv]
        rfl
  rw [heq,norm_prod]
  have hprod := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun c (_ : c∈Finset.univ) => hsingle c)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← pow_mul] at hprod
  apply hprod.trans
  rw [packetOrder,pow_add,← mul_assoc, mul_assoc _ ((1+‖transfers σ p‖)^(2*N*Fintype.card ν))]
  exact mul_le_mul_of_nonneg_left (anchor_cost σ p N)
    (mul_nonneg (Finset.prod_nonneg (fun c _ => hA c)) (by unfold P; positivity))

theorem continuum_dominated (diamond : Plane V) (σ : Equiv.Perm ν) (bands : ν→Bool)
    (t : ν→ℝ) (ord : ∀i, if bands i then t i<t (σ i) else t (σ i)<t i)
    {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ) {N : ℕ} (hN : 2≤N) (μ : Measure T) [IsFiniteMeasure μ]
    (χ : T→(ν→Spatial)→ℂ)
    (decay : ∀ n : ℕ, ∃ D : ℝ, 0≤D ∧ ∀ x q, ‖χ x q‖*(1+‖q‖)^n ≤ D)
    (F : T × (ν→Spatial) → ℂ) (hf : Measurable F)
    (hb : ∀ z, ‖F z‖ ≤ ‖χ z.1 (transfers σ z.2)‖ * ‖onShellRims diamond σ bands m ℓ N z.2‖) :
    Integrable F (μ.prod volume) := by
  obtain ⟨A,hA,h⟩ := onShellRims_bound diamond σ bands t ord hm hℓ N
  obtain ⟨D,hD,hχ⟩ := decay (packetOrder σ N)
  have hi := (integrable_const (μ:=μ) (D*A)).mul_prod (routed_integrable σ hN)
  apply hi.mono' hf.aestronglyMeasurable
  apply ae_of_all
  rintro ⟨x,p⟩
  refine (hb _).trans ((mul_le_mul_of_nonneg_left (h p) (norm_nonneg _)).trans ?_)
  change ‖χ x (transfers σ p)‖ * _ ≤ D*A*(∏ i, arcWeight N (routed σ p i))
  rw [← mul_assoc, mul_left_comm ‖χ x (transfers σ p)‖, mul_comm D]
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hχ x _) hA)
  apply Finset.prod_nonneg
  intro i _
  unfold arcWeight
  positivity

end UV.FermionWick
