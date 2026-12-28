import UV.ZeroGridInverse

/-! Control the complete polarized derivative of the logarithm on each translated lattice. The proof follows the strict subset recursion, including the empty resolvent, and every distribution of the other labels. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

open UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Matrix.Norms.L2Operator
local instance instZeroGridPolarizationMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroGridPolarizationBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

variable {b c : Bool} {C D : ℝ} {f g : K → M} {n : ℕ}


open UV.HeatLinkMarks.Log
variable {σ m : ℝ} {r : ℕ}

theorem grid_jet (j : ℕ) (hm : 0<m) (hσ : 0<σ) (T : J r) :
    ∃ C : ℝ, 0≤C ∧ ∀ (u : Fin r → UnitVector K) (q : Q r),
      Repeated false j C (massJet m σ u q T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨A,hA,H⟩ := grid_R j hm hσ
    rcases T.eq_empty_or_nonempty with h|h
    · subst T
      refine ⟨A,hA,fun u p => ?_⟩
      rw [show massJet m σ u p ∅ = propagator m σ from funext (empty_jet hm hσ u p)]
      exact H
    choose! B hB HB using ih
    choose! D hD HD using fun S (hs : S⊂T) => grid_contact j hσ T S hs
    let E := fun S => 2^j*D S*B S
    have hE (S) (hs : S∈T.ssubsets) : 0≤E S := by
      have hu := Finset.mem_ssubsets.mp hs
      exact mul_nonneg (mul_nonneg (by positivity) (hD S hu)) (hB S hu)
    refine ⟨2^j*A*(∑ S∈T.ssubsets,E S),mul_nonneg (by positivity) (Finset.sum_nonneg hE),?_⟩
    intro u p
    let F := fun S => massEntry m σ u p T S * massJet m σ u p S
    let R := fun k : K => propagator m σ (k+∑ t∈T,p t)
    have hf (S) (hs : S∈T.ssubsets) : Repeated false j (E S) (F S) := by
      have hu := Finset.mem_ssubsets.mp hs
      exact (HD S hu m u p).forget.mul (HB S hu u p)
    have he : massJet m σ u p T = R * -(∑ S∈T.ssubsets,F S) := by
      funext k
      rw [massJet_strict u p hm hσ T k,if_neg h.ne_empty,zero_sub]
      simp only [Pi.mul_apply,Pi.neg_apply,Finset.sum_apply,R,F]
    rw [he]
    exact (H.shift _).mul (repeated_sum T.ssubsets F _ hf).neg

theorem grid_selected (j : ℕ) (hσ : 0<σ) (i : Fin r) (S : J r) :
    ∃ D : ℝ,0≤D ∧ ∀ (u : Fin r → UnitVector K) (p : Q r),
      Repeated true j D (marked i σ u p S) := by
  by_cases hi : i∈S
  · have ht : S.Nonempty := ⟨i,hi⟩
    obtain ⟨D,hD,H⟩ := grid_contact j hσ S ∅ (Finset.empty_ssubset.mpr ht)
    refine ⟨D,hD,fun u p => ?_⟩
    have he : marked i σ u p S = massEntry 0 σ u p S ∅ := by
      funext k
      simp [marked,hi,massEntry,ht.ne_empty]
    rw [he]
    exact H 0 u p
  refine ⟨0,le_rfl,fun u p => ?_⟩
  rw [show marked i σ u p S = 0 by funext k; simp [marked,hi]]
  exact repeated_zero ..

theorem grid_polarized (j : ℕ) (hm : 0<m) (hσ : 0<σ) (i : Fin r) (T : J r) :
    ∃ C : ℝ,0≤C ∧ ∀ (u : Fin r → UnitVector K) (p : Q r),
      Repeated true j C (polarized i σ u p m T) := by
  choose A hA H using grid_selected j hσ i
  choose B hB L using fun S : J r => grid_jet j hm hσ S
  let E (S : J r) := 2^j * A (T\S) * B S
  have he (S : J r) : 0≤E S :=
    mul_nonneg (mul_nonneg (by positivity) (hA _)) (hB _)
  refine ⟨∑ S∈T.powerset,E S,Finset.sum_nonneg (fun S _ => he S),?_⟩
  intro u p
  let F := fun S : J r =>
    (fun k : K => marked i σ u p (T\S) (k+∑ t∈S,p t)) * massJet m σ u p S
  have h : polarized i σ u p m T = ∑ S∈T.powerset,F S := by
    funext k
    simp only [polarized,Log.mul,F,Finset.sum_apply,Pi.mul_apply]
  rw [h]
  exact repeated_sum _ _ _ fun S _ => ((H _ u p).shift _).mul (L S u p)

end UV.ChargedGrid