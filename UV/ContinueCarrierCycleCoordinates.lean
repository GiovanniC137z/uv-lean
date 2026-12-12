import UV.ContinueCarrierContinuumFock

/-! Direct charged-momentum coordinates for continuum contractions. Keep one
anchor momentum per Wick cycle and replace every other momentum by the
spatial transfer across its vertex. The map is nonsingular even with
several disconnected cycles. -/

noncomputable section
open MeasureTheory Set UV.SectorPlane
open scoped ENNReal

namespace UV.FermionWick

variable {ν : Type} [Fintype ν]

def transfers (σ : Equiv.Perm ν) (p : ν→Spatial) : ν→Spatial :=
  fun i => p i - p (σ.symm i)

def routed (σ : Equiv.Perm ν) : (ν→Spatial) →ₗ[ℝ] (ν→Spatial) := by
  classical
  exact {
    toFun := fun p i => if i = (cycleClass σ i).out then p i else transfers σ p i
    map_add' := by
      intro p q
      funext i
      simp only [Pi.add_apply,transfers]
      split <;> abel
    map_smul' := by
      intro r p
      funext i
      simp only [Pi.smul_apply,transfers,RingHom.id_apply]
      split <;> simp [smul_sub] }

omit [Fintype ν] in
theorem cycle_prev (σ : Equiv.Perm ν) (i : ν) :
    cycleClass σ (σ.symm i) = cycleClass σ i := by
  apply Quotient.sound
  exact Equiv.Perm.sameCycle_apply_left.mp (by
    rw [Equiv.apply_symm_apply])

theorem routed_ker (σ : Equiv.Perm ν) : LinearMap.ker (routed σ) = ⊥ := by
  classical
  rw [LinearMap.ker_eq_bot']
  intro p hp
  have eq (i : ν) : (if i = (cycleClass σ i).out then p i else transfers σ p i) = 0 := by
    simpa [routed] using congrFun hp i
  have anc (c : Cycle σ) : p c.out = 0 := by
    have ha : cycleClass σ c.out = c := Quotient.out_eq _
    simpa [ha] using eq c.out
  have prop (c : Cycle σ) (n : ℕ) : p ((σ^n) c.out) = 0 := by
    induction n with
    | zero => simpa using anc c
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      have hh := eq (σ ((σ^n) c.out))
      split at hh
      · next h => exact (congrArg p h).trans (anc _)
      · simpa [transfers,ih] using hh
  funext i
  have hc : σ.SameCycle (cycleClass σ i).out i := Quotient.exact (Quotient.out_eq (cycleClass σ i))
  obtain ⟨n,_,hn⟩ := hc.exists_pow_eq'
  exact (congrArg p hn.symm).trans (prop _ n)

def relativeMom (σ : Equiv.Perm ν) (p : ν→Spatial) (i : ν) :=
  p i - p (cycleClass σ i).out

theorem relativeMom_bound (σ : Equiv.Perm ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ν→Spatial) (i : ν),
      ‖relativeMom σ p i‖ ≤ C * ‖transfers σ p‖ := by
  classical
  obtain ⟨K,_,h⟩ := (routed σ).exists_antilipschitzWith (routed_ker σ)
  refine ⟨K,K.coe_nonneg,fun p i => ?_⟩
  have hb := h.le_mul_dist (relativeMom σ p) 0
  rw [dist_zero_right,map_zero,dist_zero_right] at hb
  refine ((norm_le_pi_norm _ i).trans hb).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) K.coe_nonneg)
  intro j
  simp only [routed,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · next hj =>
      have hz : relativeMom σ p j = 0 := sub_eq_zero.mpr (congrArg p hj)
      rw [hz,norm_zero]
      exact norm_nonneg _
  · convert norm_le_pi_norm (transfers σ p) j using 2
    simp only [transfers,relativeMom,cycle_prev]
    abel

def arcWeight (N : ℕ) (p : Spatial) : ℝ := ((1+‖p‖)^(2*N))⁻¹

theorem routed_integrable (σ : Equiv.Perm ν) {N : ℕ} (hN : 2≤N) :
    Integrable (fun p => ∏ i, arcWeight N (routed σ p i)) volume := by
  have hw : Integrable (arcWeight N) volume := by
    have h := integrable_one_add_norm (E:=Spatial) (μ:=volume) (r:=(2*N:ℕ))
      (by simpa using (show (3:ℝ)<(2*N:ℕ) by exact_mod_cast (show 3<2*N by omega)))
    convert h using 1
    funext p
    rw [arcWeight,Real.rpow_neg (by positivity),Real.rpow_natCast]
  let w := fun p : ν→Spatial => ∏ i, arcWeight N (p i)
  have hi : Integrable w volume := Integrable.fintype_prod (ι:=ν) (fun _ => hw)
  have hm : Measurable w := by unfold w arcWeight; fun_prop
  have hinj := LinearMap.ker_eq_bot.mp (routed_ker σ)
  have hdet : LinearMap.det (routed σ) ≠ 0 :=
    (LinearEquiv.ofBijective (routed σ) ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).isUnit_det'.ne_zero
  have hc := (routed σ).continuous_of_finiteDimensional.measurable
  apply (integrable_map_measure hm.aestronglyMeasurable hc.aemeasurable).mp
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet]
  exact hi.smul_measure ENNReal.ofReal_ne_top

theorem anchor_cost (σ : Equiv.Perm ν) (p : ν→Spatial) (N : ℕ) :
    (∏ c : Cycle σ, arcWeight N (p c.out)) ≤
      (1+‖transfers σ p‖)^(2*N*Fintype.card ν) * ∏ i, arcWeight N (routed σ p i) := by
  classical
  let f : ν→ℝ := fun i => if i = (cycleClass σ i).out then arcWeight N (p i) else 1
  have hh (c : Cycle σ) : (∏ i : CycleVertex σ c, f i.val) = arcWeight N (p c.out) := by
    let a : CycleVertex σ c := ⟨c.out,Quotient.out_eq _⟩
    have hf (i : CycleVertex σ c) : f i.val = if i = a then arcWeight N (p i.val) else 1 := by
      simp only [f,i.property,Subtype.ext_iff,a]
    simp_rw [hf]
    rw [Finset.prod_ite_eq',if_pos (Finset.mem_univ _)]
  let e : (Σ c : Cycle σ, CycleVertex σ c) ≃ ν := Equiv.sigmaFiberEquiv (cycleClass σ)
  have eq := e.prod_comp f
  rw [Fintype.prod_sigma] at eq
  have hall : (∏ c : Cycle σ, arcWeight N (p c.out)) = ∏ i, f i := by
    simp_rw [← hh]
    exact eq
  rw [hall,pow_mul,← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    unfold f arcWeight
    split <;> positivity
  intro i _
  simp only [routed,LinearMap.coe_mk,AddHom.coe_mk,f]
  split
  · apply le_mul_of_one_le_left
    · unfold arcWeight; positivity
    exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  · rw [arcWeight,← div_eq_mul_inv,one_le_div (by positivity)]
    gcongr
    exact norm_le_pi_norm _ _

end UV.FermionWick
