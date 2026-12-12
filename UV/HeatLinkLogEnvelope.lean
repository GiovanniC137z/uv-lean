import UV.HeatLinkLogDerivative

/-! Dominated cyclic trace calculus in the noncompact carrier variable. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped Classical Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks.Log
open Soft
local instance logEnMeas : MeasurableSpace DiracMatrix := borel _
local instance logEnBorel : BorelSpace DiracMatrix := ⟨rfl⟩
variable {r : ℕ} {σ m v : ℝ}

def Dom (m : ℝ) (w : ℝ → ℝ) (F : ℝ → Coeff r) :=
  ∀ T, ∃ g : K → ℝ, Integrable g ∧ (∀ k,0≤g k) ∧ ∀ v,m≤v →
    Measurable (F v T) ∧ ∀ k, ‖F v T k‖ ≤ g k * w v

theorem dom_marked (i : Fin r) (hσ : 0<σ) (u : Fin r → UnitVector K) (p : Q r) (m : ℝ) :
    Dom m (fun _ => 1) (fun _ => marked i σ u p) := by
  intro T
  by_cases hi : i∈T
  · have ht : T.Nonempty := ⟨i,hi⟩
    obtain ⟨C,_,H⟩ := mixed_contact 0 hσ T ∅ (Finset.empty_ssubset.mpr ht)
    have hc : Cap true C (marked i σ u p T) := by
      change Cap true C (fun k => marked i σ u p T k)
      simpa [marked,hi,massEntry,ht.ne_empty] using (H 0 u).cap p
    exact ⟨_,(hc.mass rfl).1.norm,fun _ => norm_nonneg _,fun _ _ => ⟨hc.meas,fun _ => by rw [mul_one]⟩⟩
  exact ⟨fun _ => 0,integrable_zero _ _ _,fun _ => le_rfl,fun _ _ => by unfold marked; simp [hi,measurable_const]⟩

theorem mass_cap (hm : 0<m) (hσ : 0<σ) (u : Fin r → UnitVector K) (p : Q r) (T : J r) :
    ∃ C : ℝ, 0≤C ∧ ∀ v,m≤v → Cap false (C*v⁻¹) (massJet v σ u p T) := by
  rcases T.eq_empty_or_nonempty with h|h
  · subst T
    refine ⟨1,zero_le_one,fun v hv => ?_⟩
    have hp := hm.trans_le hv
    rw [one_mul,show massJet v σ u p ∅ = propagator v σ from funext (empty_jet hp hσ u p)]
    exact ⟨flat_propagator_measurable hp σ,propagator_norm hp σ,by simp⟩
  obtain ⟨C,hC,H⟩ := mixed_jet 0 hm hσ T h
  refine ⟨C*m⁻¹,by positivity,fun v hv => ((H v hv u).forget.cap p).mono ?_⟩
  have hp := hm.trans_le hv
  rw [pow_two,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inv_anti₀ hm hv) hC) (by positivity)

theorem dom_mul (hm : 0<m) (hσ : 0<σ) (u : Fin r → UnitVector K) (p : Q r)
    {F : ℝ → Coeff r} {w : ℝ → ℝ} (hf : Dom m w F) :
    Dom m (fun v => w v * v⁻¹) (fun v => mul p (F v) (massJet v σ u p)) := by
  choose g hg hg0 H using hf
  choose C hC hc using mass_cap hm hσ u p
  intro T
  let f := fun S (k : K) => g (T\S) (k+∑ j∈S,p j) * C S
  refine ⟨fun k => ∑ S∈T.powerset,f S k,integrable_finset_sum _ (fun S _ =>
      ((hg _).comp_add_right _).mul_const _),
    fun k => Finset.sum_nonneg (fun S _ => mul_nonneg (hg0 _ _) (hC _)),fun v hv => ⟨?_,?_⟩⟩
  · exact Finset.measurable_sum _ fun S _ =>
      (((H _ v hv).1.comp (measurable_id.add_const _)).mul (hc S v hv).meas)
  · intro k
    unfold mul
    rw [Finset.sum_mul]
    apply (norm_sum_le ..).trans
    apply Finset.sum_le_sum
    intro S _
    have h1 := (H (T\S) v hv).2 (k+∑ j∈S,p j)
    exact (norm_mul_le ..).trans ((mul_le_mul h1 ((hc S v hv).bd k) (norm_nonneg _)
      ((norm_nonneg _).trans h1)).trans_eq (by unfold f; ring))

theorem dom_trace {F : ℝ → Coeff r} {w : ℝ → ℝ} (hf : Dom m w F) (T : J r) :
    ∃ g : K → ℝ, Integrable g ∧ (∀ k,0≤g k) ∧ ∀ v,m≤v →
      Integrable (fun k => (F v T k).trace) ∧ ∀ k, ‖(F v T k).trace‖ ≤ g k * w v := by
  obtain ⟨g,hg,h0,H⟩ := hf T
  refine ⟨_,hg.const_mul 4,fun k => mul_nonneg (by norm_num) (h0 k),fun v hv => ?_⟩
  have hb (k) : ‖(F v T k).trace‖ ≤ 4*g k * w v := by
    rw [mul_assoc]
    exact (wilson_trace_le_opnorm _).trans (mul_le_mul_of_nonneg_left ((H v hv).2 k) (by norm_num))
  exact ⟨((hg.const_mul 4).mul_const (w v)).mono'
    ((Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap.continuous.measurable.comp
      (H v hv).1).aestronglyMeasurable (ae_of_all _ hb),hb⟩

theorem cyclic_integral (p : Q r) (hp : (∑ j,p j)=0) (F G : Coeff r)
    (hf : ∀ S,Integrable (F S)) (hg : ∀ S, ∃ C, Cap false C (G S)) :
    (∫ k,(mul p F G Finset.univ k).trace) = ∫ k,(mul p G F Finset.univ k).trace := by
  let L := (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap
  have h (S) : Integrable (fun k => (F (Finset.univ\S) (k+∑ j∈S,p j) * G S k).trace) := by
    obtain ⟨C,hc⟩ := hg S
    have ht : MemLp (G S) ⊤ volume := memLp_top_of_bound hc.meas.aestronglyMeasurable C (ae_of_all _ hc.bd)
    exact L.integrable_comp (((hf _).comp_add_right _).mul_of_top_left ht)
  have h' (S) : Integrable (fun k => (G (Finset.univ\S) (k+∑ j∈S,p j) * F S k).trace) := by
    obtain ⟨C,hc⟩ := hg (Finset.univ\S)
    have ht : MemLp (fun k => G (Finset.univ\S) (k+∑ j∈S,p j)) ⊤ volume :=
      memLp_top_of_bound (hc.meas.comp (measurable_id.add_const _)).aestronglyMeasurable C
        (ae_of_all _ fun k => hc.bd _)
    exact L.integrable_comp ((hf S).mul_of_top_right ht)
  have hu : (Finset.univ : J r).powerset=Finset.univ := by ext; simp
  simp only [mul,Matrix.trace_sum,hu]
  rw [integral_finset_sum _ (fun S _ => h S),integral_finset_sum _ (fun S _ => h' S)]
  let e : J r ≃ J r := ⟨(·ᶜ),(·ᶜ),compl_compl,compl_compl⟩
  apply Fintype.sum_equiv e
  intro S
  have he : (∑ j∈S,p j) + (∑ j∈Sᶜ,p j) = 0 := (Finset.sum_add_sum_compl S p).trans hp
  simp only [show ∀ t,e t=tᶜ from fun t => rfl,←Finset.compl_eq_univ_sdiff,compl_compl]
  rw [←integral_add_right_eq_self (fun k => (G S (k+∑ j∈Sᶜ,p j) * F Sᶜ k).trace) (∑ j∈S,p j)]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by dsimp only; rw [add_assoc,he,add_zero,Matrix.trace_mul_comm]

end UV.HeatLinkMarks.Log
