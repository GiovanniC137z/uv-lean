import UV.ContinueFourierHoppingAllocation

/-! A physical ordered list of scalar insertions may enumerate its allocated
endpoints in any order. Matching uses all occurrences with multiplicity. -/

noncomputable section
namespace UV.SectorPlane

private def hopSuccEquiv {n m : ℕ} (e : Fin n ≃ Fin m) : Fin (n+1) ≃ Fin (m+1) where
  toFun := Fin.cases 0 (fun i => (e i).succ)
  invFun := Fin.cases 0 (fun j => (e.symm j).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv j := by cases j using Fin.cases <;> simp

theorem hopping_permuted_mark_positions {α : Type*} {l t : List α} (h : l.Perm t) :
    ∃ e : Fin l.length ≃ Fin t.length, ∀ i, l.get i=t.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun i => rfl⟩
  | cons x h ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨hopSuccEquiv e,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact he j
  | swap x y l =>
    let z : Fin (l.length+2) := 0
    let o : Fin (l.length+2) := z.succAbove 0
    refine ⟨Equiv.swap z o,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => change _ = (x::y::l).get (Equiv.swap z o z); rw [Equiv.swap_apply_left]; rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => change _ = (x::y::l).get (Equiv.swap z o o); rw [Equiv.swap_apply_right]; rfl
      | succ j =>
        have hz : j.succ.succ ≠ z := Fin.succ_ne_zero _
        have ho : j.succ.succ ≠ o := by
          change j.succ.succ ≠ (0 : Fin (l.length+1)).succ
          exact fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h)
        exact (congrArg (List.get (x::y::l)) (Equiv.swap_apply_of_ne_of_ne hz ho)).symm
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨e,he⟩ := ih₁
    obtain ⟨f,hf⟩ := ih₂
    exact ⟨e.trans f,fun j => (he j).trans (hf (e j))⟩

/-- The assignment list may be supplied solely up to a per-slot permutation,
also when marks repeat or have zero frequency. -/
theorem hopping_site_multiset_cover {A S : Type*} [Fintype A] [DecidableEq S]
    (site : A → S) (freq : A → ℝ) (l : S → List ℝ)
    (hl : ∀ s, (l s).Perm (hoppingSiteList site freq s)) :
    ∃ R : ((s : S) × Fin (l s).length) ≃ A, ∀ i, (l i.1).get i.2=freq (R i) := by
  classical
  choose E hE using fun s => hopping_permuted_mark_positions (hl s)
  obtain ⟨r,hr⟩ := hopping_site_list_cover site freq (hoppingSiteList site freq) (fun _ => rfl)
  let e := Equiv.sigmaCongrRight E
  exact ⟨e.trans r, fun i => (hE i.1 i.2).trans (hr (e i))⟩

variable {V E X : Type*} [Fintype E] [Fintype X] [DecidableEq V] {N : V → ℕ}

/-- All allowed assignments of Coulomb ends and exterior probes into the
n+2 slots of closed loops produce the required opposite frequency routing. -/
theorem hopping_closed_mark_multiset (L : (v : V) → HoppingFourierLoop (N v)) (kind : E → OrderedPhotonKind)
    [DecidablePred (fun e => kind e=.coulomb)] (q : E → OSFourSpace) (x : X → ℝ)
    (site : HoppingScalarEnd kind ⊕ X → (v : V) × Fin (N v+2))
    (hl : ∀ v j, ((L v).time j).marks.Perm (hoppingSiteList site (Sum.elim (hoppingScalarFrequency kind q) x) ⟨v,j⟩)) :
    ∃ R : HoppingFourierMark L ≃ HoppingScalarEnd kind ⊕ X,
      ∀ e : HoppingScalarEnd kind, let i := R.symm (.inl e)
      ((L i.1).time i.2.1).marks.get i.2.2 = hoppingScalarFrequency kind q e := by
  let f := fun v j => ((L v).time j).marks
  obtain ⟨r,hr⟩ := hopping_site_multiset_cover site (Sum.elim (hoppingScalarFrequency kind q) x)
    (fun s => f s.1 s.2) (fun s => hl s.1 s.2)
  let a := Equiv.sigmaAssoc (fun v j => Fin (f v j).length)
  let R := a.symm.trans r
  refine ⟨R,fun e => ?_⟩
  simpa only [Equiv.apply_symm_apply,Sum.elim_inl] using hr (r.symm (.inl e))

/-- The same construction for a mixed collection of open and closed
components uses exactly n+1 or n+2 available intervals respectively. -/
theorem hopping_component_mark_multiset {c : V → Bool} (L : (v : V) → HoppingFourierComponent (c v) (N v))
    (kind : E → OrderedPhotonKind) [DecidablePred (fun e => kind e=.coulomb)]
    (q : E → OrderedTorusTransfer) (x : X → ℝ)
    (site : HoppingScalarEnd kind ⊕ X → (v : V) × Fin (N v+if c v then 2 else 1))
    (hl : ∀ v j, ((L v).time j).marks.Perm (hoppingSiteList site
      (Sum.elim (fun i : HoppingScalarEnd kind => if i.2 then (q i.1).2 else -(q i.1).2) x) ⟨v,j⟩)) :
    ∃ R : HoppingComponentMark L ≃ HoppingScalarEnd kind ⊕ X,
      ∀ e : HoppingScalarEnd kind, hoppingComponentFrequency L (R.symm (.inl e)) =
        if e.2 then (q e.1).2 else -(q e.1).2 := by
  let f := fun v j => ((L v).time j).marks
  let ω := fun i : HoppingScalarEnd kind => if i.2 then (q i.1).2 else -(q i.1).2
  obtain ⟨r,hr⟩ := hopping_site_multiset_cover site (Sum.elim ω x) (fun s => f s.1 s.2) (fun s => hl s.1 s.2)
  let a := Equiv.sigmaAssoc (fun v j => Fin (f v j).length)
  let R := a.symm.trans r
  refine ⟨R,fun e => ?_⟩
  simpa only [Equiv.apply_symm_apply,Sum.elim_inl] using hr (r.symm (.inl e))

end UV.SectorPlane
