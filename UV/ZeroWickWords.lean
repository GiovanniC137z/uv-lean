import UV.ZeroMaxwellWick

/-! A finite sum of labelled words. Products concatenate the lists,
retaining the order and multiplicity of coincident insertions. The
evaluation theorem applies to every expansion with the stated values. -/

noncomputable section
open MeasureTheory UV.NextCurvatureLaw UV.MarkedRoot.OrderedAction
namespace UV.HeatLinkMaxwell

structure WickForm (I : Type) where
  terms : Type
  finite : Fintype terms
  coeff : terms → ℂ
  slots : terms → List I

attribute [instance] WickForm.finite

variable {I : Type} {F : I → Sample → ℂ} {f g : Sample → ℂ}

def value (F : I → Sample → ℂ) (P : WickForm I) (X : Sample) :=
  ∑ j, P.coeff j * ((P.slots j).map fun i => F i X).prod

def contraction (K : I → I → ℂ) (P : WickForm I) :=
  ∑ j, P.coeff j * pairingSum K (P.slots j)

def Expansion (F : I → Sample → ℂ) (f : Sample → ℂ) :=
  ∃ P : WickForm I, ∀ X ∈ regularSet, f X = value F P X

theorem expansion_constant (F : I → Sample → ℂ) (c : ℂ) : Expansion F (fun _ => c) :=
  ⟨⟨Unit,inferInstance,fun _ => c,fun _ => []⟩,fun X _ => by simp [value]⟩

theorem expansion_slot (F : I → Sample → ℂ) (i : I) : Expansion F (F i) :=
  ⟨⟨Unit,inferInstance,fun _ => 1,fun _ => [i]⟩,fun X _ => by simp [value]⟩

theorem expansion_eq (h : Expansion F f) (he : ∀ X ∈ regularSet, g X = f X) :
    Expansion F g := by
  obtain ⟨P,hP⟩ := h
  exact ⟨P,fun X hx => (he X hx).trans (hP X hx)⟩

theorem expansion_add (hf : Expansion F f) (hg : Expansion F g) :
    Expansion F (fun X => f X + g X) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨⟨P.terms ⊕ Q.terms,inferInstance,Sum.elim P.coeff Q.coeff,
    Sum.elim P.slots Q.slots⟩,fun X hx => ?_⟩
  rw [hP X hx,hQ X hx]
  simp only [value,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem expansion_mul (hf : Expansion F f) (hg : Expansion F g) :
    Expansion F (fun X => f X * g X) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨⟨P.terms × Q.terms,inferInstance,fun p => P.coeff p.1 * Q.coeff p.2,
    fun p => P.slots p.1 ++ Q.slots p.2⟩,fun X hx => ?_⟩
  rw [hP X hx,hQ X hx]
  simp only [value,Fintype.sum_prod_type,List.map_append,List.prod_append,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem expansion_pow (hf : Expansion F f) (k : ℕ) :
    Expansion F (fun X => f X ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using expansion_constant F 1
  | succ k ih => simpa only [pow_succ] using expansion_mul ih hf

theorem expansion_sum {J : Type} (S : Finset J) {u : J → Sample → ℂ}
    (h : ∀ j ∈ S, Expansion F (u j)) :
    Expansion F (fun X => ∑ j ∈ S, u j X) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using expansion_constant F 0
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact expansion_add (h j (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem expansion_prod {J : Type} (S : Finset J) {u : J → Sample → ℂ}
    (h : ∀ j ∈ S, Expansion F (u j)) :
    Expansion F (fun X => ∏ j ∈ S, u j X) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using expansion_constant F 1
  | @insert j S hj ih =>
    simp only [Finset.prod_insert hj]
    exact expansion_mul (h j (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def WickLaw (F : I → Sample → ℂ) (K : I → I → ℂ) :=
  ∀ l : List I, Integrable (fun X => (l.map fun i => F i X).prod) (commonGaussian 4) ∧
    (∫ X, (l.map fun i => F i X).prod ∂commonGaussian 4) = pairingSum K l

theorem evaluate_form {K : I → I → ℂ} (hw : WickLaw F K) (P : WickForm I)
    (h : ∀ X ∈ regularSet, f X = value F P X) :
    Integrable f (commonGaussian 4) ∧ (∫ X, f X ∂commonGaussian 4) = contraction K P := by
  have he : f =ᵐ[commonGaussian 4] value F P := regular_ae.mono h
  have hi (j : P.terms) := (hw (P.slots j)).1.const_mul (P.coeff j)
  refine ⟨(integrable_finset_sum _ (fun j _ => hi j)).congr he.symm,?_⟩
  rw [integral_congr_ae he]
  unfold value contraction
  rw [integral_finset_sum _ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,(hw (P.slots j)).2]

end UV.HeatLinkMaxwell