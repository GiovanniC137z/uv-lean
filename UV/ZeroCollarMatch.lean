import UV.ZeroCollarModes
import

/-! Finite rank inequalities imply a heat-sum bound by matching from the largest cost down. This avoids choosing or sorting a global enumeration of a Hilbert basis. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {t : ℝ}

def Ranks (f : ι → ℝ) (g : κ → ℝ) :=
  ∀ (s : Finset ι) (w : ℝ),0≤w → (∀ i∈s,f i≤w) →
    ∃ r : Finset κ,s.card≤r.card ∧ ∀ j∈r,g j≤w

theorem match_finite (hf : ∀ i,0≤f i) (h : Ranks f g) (ht : 0≤t) (s : Finset ι) :
    ∃ r : Finset κ,r.card=s.card ∧
      ∑ i∈s,exp (-t*f i) ≤ ∑ j∈r,exp (-t*g j) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · exact ⟨∅,by simp [hs]⟩
    obtain ⟨i,hi,hw⟩ := Finset.exists_max_image s f hs
    obtain ⟨r,hr,hb⟩ := h s (f i) (hf i) hw
    obtain ⟨b,he,hc⟩ := ih _ (Finset.erase_ssubset hi)
    have hlt : b.card<r.card := lt_of_lt_of_le
      (he.trans_lt (Finset.card_erase_lt_of_mem hi)) hr
    obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨insert j b,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hj',he,Finset.card_erase_add_one hi]
    rw [Finset.sum_insert hj',←Finset.add_sum_erase _ _ hi]
    exact add_le_add (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (hb j hj) (neg_nonpos.mpr ht))) hc

theorem match_trace (hf : ∀ i,0≤f i) (h : Ranks f g) (ht : 0≤t)
    (hg : Summable fun j => exp (-t*g j)) :
    (Summable fun i => exp (-t*f i)) ∧
    (∑' i,exp (-t*f i))≤∑' j,exp (-t*g j) := by
  have hi (s : Finset ι) : ∑ i∈s,exp (-t*f i) ≤ ∑' j,exp (-t*g j) := by
    obtain ⟨r,_,hr⟩ := match_finite hf h ht s
    exact hr.trans (hg.sum_le_tsum r (fun _ _ => exp_nonneg _))
  have hs : Summable (fun i => exp (-t*f i)) := summable_of_sum_le (fun _ => exp_nonneg _) hi
  exact ⟨hs,le_of_tendsto hs.hasSum (.of_forall hi)⟩

end UV.QuarticTrace