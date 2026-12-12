import UV.HeatLinkMixedSource

/-! Uniform mixed bounds on the actual inverse. The first two free
resolvents yield the integrable mass factor. Higher inverse powers are
controlled using the fixed strictly positive lower mass. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped Classical Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks.Soft
local instance instMeasurableSpaceHeatLinkMixedJet : MeasurableSpace DiracMatrix := borel _
local instance instBorelSpaceHeatLinkMixedJet : BorelSpace DiracMatrix := ⟨rfl⟩
local instance instSecondCountableTopologyHeatLinkMixedJet : SecondCountableTopology (UnitVector K) :=
  inferInstanceAs (SecondCountableTopology (↥{u : K | ‖u‖=1}))
variable {r n : ℕ} {σ m v C : ℝ}

theorem empty_jet (hv : 0<v) (hσ : 0<σ) (u : Fin r → UnitVector K) (p : Q r) (k : K) :
    massJet v σ u p ∅ k = propagator v σ k := by
  rw [massJet_strict u p hv hσ]
  simp [Finset.ssubsets]

private def Uniform (n : ℕ) (m σ : ℝ) (T : Finset (Fin r)) :=
  ∃ C : ℝ, 0≤C ∧ ∀ (v : ℝ), m≤v → ∀ u : Fin r → UnitVector K,
    Mixed false n (C*v⁻¹) (fun q k => massJet v σ u q T k)

private theorem jet_bound_step (hm : 0<m) (hσ : 0<σ) (T : Finset (Fin r)) (hT : T.Nonempty)
    (ih : ∀ S⊂T,Uniform n m σ S) :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : ℝ),m≤v → ∀ u : Fin r → UnitVector K,
      Mixed true n (C*v⁻¹^2) (fun q k => massJet v σ u q T k) := by
  obtain ⟨A,hA,H⟩ := mixed_R r n hm hσ
  unfold Uniform at ih
  choose! B hB HB using ih
  choose! D hD HD using fun S (h : S ⊂ T) => mixed_contact n hσ T S h
  let E := fun S => 2^n*D S*B S
  have hE (S) (h : S∈T.ssubsets) : 0≤E S := by
    have hs := Finset.mem_ssubsets.mp h
    exact mul_nonneg (mul_nonneg (by positivity) (hD S hs)) (hB S hs)
  refine ⟨2^n*A*(∑ S∈T.ssubsets,E S),mul_nonneg (by positivity) (Finset.sum_nonneg hE),fun v hv u => ?_⟩
  let F := fun S (q : Q r) (k : K) => massEntry v σ u q T S k * massJet v σ u q S k
  let R := fun (q : Q r) (k : K) => propagator v σ (k+∑ j∈T,q j)
  have hR : Mixed false n (A*v⁻¹) R := H v hv _ (transfer_shift T)
  have hf (S) (h : S∈T.ssubsets) : Mixed true n (E S*v⁻¹) (F S) := by
    have hs := Finset.mem_ssubsets.mp h
    exact ((HD S hs v u).mul (HB S hs v hv u)).mono (le_of_eq (by unfold E; ring))
  have he : (fun (q : Q r) (k : K) => massJet v σ u q T k) = R * -(∑ S∈T.ssubsets,F S) := by
    funext q k
    rw [massJet_strict u q (hm.trans_le hv) hσ T k,if_neg hT.ne_empty,zero_sub]
    simp only [Pi.mul_apply,Pi.neg_apply,Finset.sum_apply,R,F]
  rw [he]
  exact (hR.mul (mixed_sum T.ssubsets F _ hf).neg).mono (le_of_eq (by rw [←Finset.sum_mul]; ring))

private theorem jet_uniform (n : ℕ) (hm : 0<m) (hσ : 0<σ) (T : Finset (Fin r)) : Uniform n m σ T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · subst T
      obtain ⟨A,hA,H⟩ := mixed_R r n hm hσ
      refine ⟨A,hA,fun v hv u => ?_⟩
      simpa only [empty_jet (hm.trans_le hv) hσ,Finset.sum_empty,add_zero] using H v hv _ (transfer_shift ∅)
    · obtain ⟨C,hC,L⟩ := jet_bound_step hm hσ T h ih
      refine ⟨C*m⁻¹,by positivity,fun v hv u => (L v hv u).forget.mono ?_⟩
      have hp := hm.trans_le hv
      rw [pow_two,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inv_anti₀ hm hv) hC) (by positivity)

theorem mixed_jet (n : ℕ) (hm : 0<m) (hσ : 0<σ) (T : Finset (Fin r)) (hT : T.Nonempty) :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : ℝ),m≤v → ∀ u : Fin r → UnitVector K,
      Mixed true n (C*v⁻¹^2) (fun q k => massJet v σ u q T k) :=
  jet_bound_step hm hσ T hT (fun S _ => jet_uniform n hm hσ S)

theorem massJet_measurable (hm : 0<m) (hσ : 0<σ) (T : Finset (Fin r)) :
    Measurable (fun z : ((Fin r → UnitVector K) × Q r) × ℝ × K =>
      massJet (max m z.2.1) σ z.1.1 z.1.2 T z.2.2) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    let R := fun z : (((Fin r → UnitVector K) × Q r) × ℝ × K) => propagator (max m z.2.1) σ (z.2.2+∑ j∈T,z.1.2 j)
    have hr : Continuous R := by
      apply continuous_iff_continuousAt.mpr
      intro z
      let D := fun z : (((Fin r → UnitVector K) × Q r) × ℝ × K) => ((max m z.2.1:ℝ):ℂ) • (1:M) + kinetic σ (z.2.2+∑ j∈T,z.1.2 j)
      have hc : Continuous D := by
        have hk := (kinetic_smooth σ).continuous
        unfold D
        fun_prop
      have hU : IsUnit (D z) := free_symbol_isUnit (hm.trans_le (le_max_left m z.2.1)) _ _
      obtain ⟨a,ha⟩ := hU
      have he : R = Ring.inverse ∘ D := by funext x; simp [R,propagator,D,Matrix.nonsing_inv_eq_ringInverse]
      rw [he]
      apply ContinuousAt.comp _ hc.continuousAt
      rw [←ha]
      exact NormedRing.inverse_continuousAt a
    have hEntry (S : Finset (Fin r)) :
        Measurable (fun z : (((Fin r → UnitVector K) × Q r) × ℝ × K) => massEntry (max m z.2.1) σ z.1.1 z.1.2 T S z.2.2) := by
      unfold massEntry
      apply Measurable.add
      · split <;> fun_prop
      · let F := fun b : (((Fin r → UnitVector K) × Q r) × ℝ × K)×K => (phase (b.1.2.2+∑ j∈S,b.1.1.2 j) b.2 *
          ∏ j∈T\S,chordLeg (b.1.1.1 j) (b.1.1.2 j) 0 b.2) • spinKernel σ b.2
        have hc : Continuous F := by
          have hs : Continuous (spinKernel σ) := by
            unfold spinKernel density wilsonHeatWindow diracSlash
            apply Continuous.smul (by fun_prop)
            exact continuous_finset_sum _ fun j _ =>
              (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous).smul continuous_const
          apply Continuous.smul _ (hs.comp continuous_snd)
          apply Continuous.mul (by unfold phase; fun_prop)
          apply continuous_finset_prod
          intro j _
          unfold chordLeg
          apply Continuous.mul (by fun_prop)
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          unfold phase
          fun_prop
        exact (hc.stronglyMeasurable.integral_prod_right').measurable
    simp_rw [massJet_strict _ _ (hm.trans_le (le_max_left m _)) hσ T]
    apply hr.measurable.mul
    apply Measurable.sub measurable_const
    exact Finset.measurable_sum _ fun S h => (hEntry S).mul (ih S (Finset.mem_ssubsets.mp h))

end UV.HeatLinkMarks.Soft
