import UV.HeatLinkMarkedInverseJet

/-! Ward cancellation for the *whole* mixed jet. The zero momentum
leg ranges through all slots by splitting a power set according to
whether the label has already occurred. No conservation law is used. -/

noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped Classical Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatLinkMarks
local instance instMeasurableSpaceHeatLinkMarkedWard : MeasurableSpace DiracMatrix := borel _
local instance instBorelSpaceHeatLinkMarkedWard : BorelSpace DiracMatrix := ⟨rfl⟩
variable {r : ℕ} {σ m : ℝ}
variable (u : Fin r → UnitVector OSFourSpace) (p : Fin r → OSFourSpace)

private theorem hop_integrand (hσ : 0<σ) (S : Finset (Fin r)) (k : OSFourSpace) :
    let f := fun z => (phase k z * ∏ j ∈ S,chordLeg (u j) (p j) 0 z) • spinKernel σ z
    Integrable f ∧ ∀ z, ‖f z‖ ≤ ‖z‖^S.card*‖spinKernel σ z‖ := by
  intro f
  have leg (i) : Continuous (chordLeg (u i) (p i) 0) := by
    unfold chordLeg
    apply Continuous.mul (by fun_prop)
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold phase
    fun_prop
  have spin : Measurable (spinKernel σ) := by
    unfold spinKernel density wilsonHeatWindow diracSlash
    apply Measurable.smul (by fun_prop)
    exact Finset.measurable_sum _ fun j _ => (Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj j).continuous.measurable).smul_const _
  have wave : Continuous (phase k) := by unfold phase; fun_prop
  have hb (z) : ‖f z‖ ≤ ‖z‖^S.card*‖spinKernel σ z‖ := by
    dsimp [f]
    rw [norm_smul,norm_mul,phase_norm,one_mul,norm_prod]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun t : ℝ => phase (p i) (0+t • z)) (C := (1:ℝ)) (fun t _ => (phase_norm _ _).le)
    simp only [sub_zero,abs_one,mul_one] at h
    simp only [chordLeg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans
      ((abs_real_inner_le_norm z (u i).val).trans_eq (by rw [(u i).property,mul_one]))
  exact ⟨(spin_moment hσ S.card).mono' ((wave.measurable.mul (Finset.measurable_prod _
    fun i _ => (leg i).measurable)).smul spin).aestronglyMeasurable (ae_of_all _ hb), hb⟩

theorem marked_hop_flat_derivative (hσ : 0<σ) (S : Finset (Fin r))
    (i : Fin r) (hi : i∉S) (hp : p i = 0) (k : OSFourSpace) (t : ℝ) :
    HasDerivAt (fun b : ℝ => markedSourceHop σ u p S (k+b • (u i).val))
      (markedSourceHop σ u p (insert i S) (k+t • (u i).val)) t := by
  let F := fun (J : Finset (Fin r)) (s : ℝ) z =>
    (phase (k+s • (u i).val) z * ∏ j ∈ J,chordLeg (u j) (p j) 0 z) • spinKernel σ z
  have hD (z : OSFourSpace) (s : ℝ) :
      HasDerivAt (fun b => F S b z) (F (insert i S) s z) s := by
    have he : HasDerivAt (fun b : ℝ => phase (k+b • (u i).val) z)
        (phase (k+s • (u i).val) z * (Complex.I * (⟪z,(u i).val⟫:ℝ))) s := by
      have d := ((((hasDerivAt_id s).mul_const ⟪z,(u i).val⟫).const_add ⟪z,k⟫))
      have hh := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s d).mul_const Complex.I).cexp
      simpa only [phase,inner_add_right,real_inner_smul_right,one_mul,id_eq,Complex.ofRealCLM_apply,
        mul_comm] using hh
    have hh := (he.mul_const (∏ j ∈ S,chordLeg (u j) (p j) 0 z)).smul_const (spinKernel σ z)
    dsimp only [F]
    rw [Finset.prod_insert hi, hp,show chordLeg (u i) 0 0 z =
      Complex.I * (⟪z,(u i).val⟫:ℝ) by simp [chordLeg,phase],←mul_assoc]
    exact hh
  have hf (J) (b : ℝ) := hop_integrand u p hσ J (k+b • (u i).val)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (x₀ := t) (F := F S) (F' := F (insert i S))
    (bound := fun z => ‖z‖^(insert i S).card*‖spinKernel σ z‖) (show (0:ℝ)<1 by norm_num)
    (Filter.Eventually.of_forall fun b => (hf S b).1.aestronglyMeasurable)
    (hf S t).1 (hf _ t).1.aestronglyMeasurable (ae_of_all _ fun z b _ => (hf _ b).2 z)
    (spin_moment hσ _) (ae_of_all _ fun z b _ => hD z b)).2

def massJet (m σ : ℝ) (u : Fin r → UnitVector OSFourSpace) (p : Fin r → OSFourSpace)
    (T : Finset (Fin r)) (k : OSFourSpace) : DiracMatrix :=
  (Ring.inverse (markedSourceFree m σ p k + markedSourcePerturbation σ u p k)) T ∅

def massEntry (m σ : ℝ) (u : Fin r → UnitVector OSFourSpace) (p : Fin r → OSFourSpace)
    (T S : Finset (Fin r)) (k : OSFourSpace) : DiracMatrix :=
  (if T=S then (m:ℂ) • (1:DiracMatrix) else 0) +
    markedSourceHop σ u p (T\S) (k+∑ j∈S,p j)

theorem massEntry_self (m : ℝ) (hσ : 0<σ) (T : Finset (Fin r)) (k : OSFourSpace) :
    massEntry m σ u p T T k = (m:ℂ) • (1:DiracMatrix) + kinetic σ (k+∑ j∈T,p j) := by
  simp [massEntry,markedSourceHop,←spin_transform hσ,plusTransform]

theorem massJet_equation (hm : 0<m) (hσ : 0<σ) (T : Finset (Fin r)) (k : OSFourSpace) :
    ∑ S ∈ T.powerset,massEntry m σ u p T S k * massJet m σ u p S k =
      if T = ∅ then 1 else 0 := by
  let D := markedSourceFree m σ p k + markedSourcePerturbation σ u p k
  have he : D * Ring.inverse D = 1 := Ring.mul_inverse_cancel _ (marked_source_inverse_unit hm σ u p k).2.1
  have h := congrArg (fun A : SourceJetMatrix r => A T ∅) he
  dsimp only at h
  rw [Matrix.mul_apply,Matrix.one_apply] at h
  rw [←h,←Finset.sum_subset (Finset.subset_univ T.powerset)]
  · apply Finset.sum_congr rfl
    intro S hS
    apply congrArg (· * massJet m σ u p S k)
    have hs := Finset.mem_powerset.mp hS
    by_cases ht : T=S
    · subst S
      simp [D,markedSourceFree,markedSourcePerturbation,massEntry_self u p m hσ, show ¬T⊂T from fun h => h.2 h.1]
    · have hst : S⊂T := Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm ht⟩
      simp [massEntry,D,markedSourceFree,markedSourcePerturbation,ht,hst]
  · intro S _ hS
    have hs : ¬S⊆T := mt Finset.mem_powerset.mpr hS
    have ht : T≠S := fun h => hs (h ▸ Finset.Subset.refl _)
    have hn : ¬S⊂T := fun h => hs h.1
    simp [D,markedSourceFree,markedSourcePerturbation,ht,hn]

theorem massJet_strict (hm : 0<m) (hσ : 0<σ) (T : Finset (Fin r)) (k : OSFourSpace) :
    massJet m σ u p T k = propagator m σ (k+∑ j∈T,p j) *
      ((if T = ∅ then 1 else 0) - ∑ S ∈ T.ssubsets,massEntry m σ u p T S k * massJet m σ u p S k) := by
  rw [←massJet_equation u p hm hσ T k,
    ←Finset.add_sum_erase T.powerset _ (Finset.mem_powerset.mpr (Finset.Subset.refl T))]
  rw [Finset.ssubsets,add_sub_cancel_right,massEntry_self u p m hσ,propagator,
    Matrix.nonsing_inv_eq_ringInverse,Ring.inverse_mul_cancel_left _ _ (free_symbol_isUnit hm σ _)]

private theorem massEntry_derivative (T S : Finset (Fin r)) (hST : S⊆T) (hσ : 0<σ)
    (m : ℝ) (i : Fin r) (hi : i∉T) (hp : p i=0) (k : OSFourSpace) (t : ℝ) :
    HasDerivAt (fun b : ℝ => massEntry m σ u p T S (k+b • (u i).val))
      (massEntry m σ u p (insert i T) S (k+t • (u i).val)) t := by
  have his : i∉S := fun h => hi (hST h)
  have hne : insert i T ≠ S := fun h => his (h ▸ Finset.mem_insert_self ..)
  have hsub : insert i T \ S = insert i (T\S) := by ext x; simp; grind
  have hn : i ∉ T\S := fun h => hi (Finset.mem_sdiff.mp h).1
  simp only [massEntry,if_neg hne,zero_add,hsub,add_right_comm k _ (∑ j∈S,p j)]
  exact (marked_hop_flat_derivative u p hσ (T\S) i hn hp (k+∑ j∈S,p j) t).const_add _

/-- Differentiating the inverse in the carrier momentum inserts a zero
momentum photon in all available positions. The extra label can belong to
a contact of any arity, including one created by splitting a free inverse. -/
theorem massJet_flat_derivative (hm : 0<m) (hσ : 0<σ) (i : Fin r) (hp : p i = 0)
    (k : OSFourSpace) (t : ℝ) (T : Finset (Fin r)) (hi : i∉T) :
    HasDerivAt (fun b : ℝ => massJet m σ u p T (k+b • (u i).val))
      (massJet m σ u p (insert i T) (k+t • (u i).val)) t := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
  let K := fun b : ℝ => k+b • (u i).val
  let D := fun J S (b : ℝ) => massEntry m σ u p J S (K b)
  let F := fun J (b : ℝ) => massJet m σ u p J (K b)
  have dh (S) (h : S⊆T) := massEntry_derivative u p T S h hσ m i hi hp k t
  have fh (S) (h : S⊂T) := ih S h (fun hs => hi (h.1 hs))
  have fd : DifferentiableAt ℝ (F T) t := by
    have fe : F T = fun b => propagator m σ (K b+∑ j∈T,p j) *
        ((if T = ∅ then 1 else 0) - ∑ S ∈ T.ssubsets,D T S b * F S b) :=
      funext fun _ => massJet_strict u p hm hσ T _
    rw [fe]
    apply DifferentiableAt.mul
    · simp only [K,add_right_comm k _ (∑ j∈T,p j)]
      exact (flat_free_derivative hm σ (u i) (k+∑ j∈T,p j) t).differentiableAt
    · apply DifferentiableAt.sub (differentiableAt_const _)
      apply DifferentiableAt.fun_sum
      intro S hS
      have hs := Finset.mem_ssubsets.mp hS
      exact ((dh S hs.1).mul (fh S hs)).differentiableAt
  let G := fun S => if S=T then deriv (F T) t else F (insert i S) t
  have hf (S) (hs : S⊆T) : HasDerivAt (F S) (G S) t := by
    by_cases he : S=T
    · subst S; simpa [G] using fd.hasDerivAt
    · rw [show G S=F (insert i S) t from if_neg he]
      exact fh S (Finset.ssubset_iff_subset_ne.mpr ⟨hs,he⟩)
  have hd : HasDerivAt (fun b => ∑ S ∈ T.powerset,D T S b*F S b)
      (∑ S ∈ T.powerset, (D (insert i T) S t * F S t + D T S t * G S)) t := by
    exact HasDerivAt.fun_sum fun S h => (dh S (Finset.mem_powerset.mp h)).mul (hf S (Finset.mem_powerset.mp h))
  have eq : (fun b => ∑ S ∈ T.powerset,D T S b*F S b) = fun _ => if T=∅ then 1 else 0 :=
    funext fun _ => massJet_equation u p hm hσ T _
  rw [eq] at hd
  have hz := hd.unique (hasDerivAt_const t _)
  rw [Finset.sum_add_distrib] at hz
  have he := massJet_equation u p hm hσ (insert i T) (K t)
  rw [Finset.sum_powerset_insert hi,if_neg (Finset.insert_ne_empty i T)] at he
  have hs : (∑ S ∈ T.powerset,D T S t * G S) =
      ∑ S ∈ T.powerset,D (insert i T) (insert i S) t * F (insert i S) t :=
    add_left_cancel (hz.trans he.symm)
  have de (S) (h : S⊆T) : D (insert i T) (insert i S) t = D T S t := by
    have his : i∉S := fun hs => hi (h hs)
    have hiT : insert i T=insert i S ↔ T=S := by
      refine ⟨fun he => ?_,fun he => he ▸ rfl⟩
      simpa [hi,his] using congrArg (fun A => Finset.erase A i) he
    have hsub : insert i T \ insert i S = T\S := by ext x; simp; grind
    simp [D,massEntry,hiT,hsub,Finset.sum_insert his,hp]
  have hds := Finset.sum_congr (s₁ := T.powerset) rfl (fun S h =>
    congrArg (· * F (insert i S) t) (de S (Finset.mem_powerset.mp h)))
  rw [hds,←sub_eq_zero,←Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem T
    (Finset.mem_powerset.mpr (Finset.Subset.refl T))] at hs
  · have hc : IsUnit (D T T t) := by
      dsimp only [D]
      rw [massEntry_self u p m hσ]
      exact free_symbol_isUnit hm σ _
    have ee := hc.mul_left_cancel (sub_eq_zero.mp hs)
    rw [show G T = deriv (F T) t from if_pos rfl] at ee
    have hdT := fd.hasDerivAt
    rw [ee] at hdT
    exact hdT
  · intro S _ hn
    simp [G,hn]

end UV.HeatLinkMarks
