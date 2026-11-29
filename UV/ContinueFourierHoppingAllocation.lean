import UV.ContinueFourierHoppingTorusPhoton

/-! Construct the routing certificate by assigning each actual marked end to
one carrier interval. Distinct labels survive coincident frequencies. -/

noncomputable section
namespace UV.SectorPlane

variable {A S : Type*} [Fintype A]

def hoppingSiteList [DecidableEq S] (site : A → S) (freq : A → ℝ) (s : S) : List ℝ :=
  List.ofFn fun j : Fin (Fintype.card {k // site k=s}) => freq (((Fintype.equivFin {k // site k=s}).symm j).val)

theorem hopping_site_list_cover [DecidableEq S] (site : A → S) (freq : A → ℝ)
    (l : S → List ℝ) (hl : ∀ s, l s = hoppingSiteList site freq s) :
    ∃ R : ((s : S) × Fin (l s).length) ≃ A, ∀ i, (l i.1).get i.2=freq (R i) := by
  classical
  have hfun : l=hoppingSiteList site freq := funext hl
  subst l
  have hlen (s) : (hoppingSiteList site freq s).length=Fintype.card {k // site k=s} := by simp [hoppingSiteList]
  let e := fun s => (finCongr (hlen s)).trans (Fintype.equivFin {k // site k=s}).symm
  let R := (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv site)
  refine ⟨R,?_⟩
  rintro ⟨s,i⟩
  change (hoppingSiteList site freq s).get i = freq (((Fintype.equivFin {k // site k=s}).symm (Fin.cast (hlen s) i)).val)
  simp only [List.get_eq_getElem]
  simp [hoppingSiteList]
  rfl

variable {V E X : Type*} [Fintype E] [Fintype X] [DecidableEq V] {N : V → ℕ}

/-- All allowed assignments of Coulomb ends and exterior probes into the
n+2 slots of closed loops produce the required opposite frequency routing. -/
theorem hopping_closed_mark_assignment (L : (v : V) → HoppingFourierLoop (N v)) (kind : E → OrderedPhotonKind)
    [DecidablePred (fun e => kind e=.coulomb)] (q : E → OSFourSpace) (x : X → ℝ)
    (site : HoppingScalarEnd kind ⊕ X → (v : V) × Fin (N v+2))
    (hl : ∀ v j, ((L v).time j).marks = hoppingSiteList site (Sum.elim (hoppingScalarFrequency kind q) x) ⟨v,j⟩) :
    ∃ R : HoppingFourierMark L ≃ HoppingScalarEnd kind ⊕ X,
      ∀ e : HoppingScalarEnd kind, let i := R.symm (.inl e)
      ((L i.1).time i.2.1).marks.get i.2.2 = hoppingScalarFrequency kind q e := by
  let f := fun v j => ((L v).time j).marks
  obtain ⟨r,hr⟩ := hopping_site_list_cover site (Sum.elim (hoppingScalarFrequency kind q) x)
    (fun s => f s.1 s.2) (fun s => hl s.1 s.2)
  let a := Equiv.sigmaAssoc (fun v j => Fin (f v j).length)
  let R := a.symm.trans r
  refine ⟨R,fun e => ?_⟩
  simpa only [Equiv.apply_symm_apply,Sum.elim_inl] using hr (r.symm (.inl e))

/-- The same construction for a mixed collection of open and closed
components uses exactly n+1 or n+2 available intervals respectively. -/
theorem hopping_component_mark_assignment {c : V → Bool} (L : (v : V) → HoppingFourierComponent (c v) (N v))
    (kind : E → OrderedPhotonKind) [DecidablePred (fun e => kind e=.coulomb)]
    (q : E → OrderedTorusTransfer) (x : X → ℝ)
    (site : HoppingScalarEnd kind ⊕ X → (v : V) × Fin (N v+if c v then 2 else 1))
    (hl : ∀ v j, ((L v).time j).marks = hoppingSiteList site
      (Sum.elim (fun i : HoppingScalarEnd kind => if i.2 then (q i.1).2 else -(q i.1).2) x) ⟨v,j⟩) :
    ∃ R : HoppingComponentMark L ≃ HoppingScalarEnd kind ⊕ X,
      ∀ e : HoppingScalarEnd kind, hoppingComponentFrequency L (R.symm (.inl e)) =
        if e.2 then (q e.1).2 else -(q e.1).2 := by
  let f := fun v j => ((L v).time j).marks
  let ω := fun i : HoppingScalarEnd kind => if i.2 then (q i.1).2 else -(q i.1).2
  obtain ⟨r,hr⟩ := hopping_site_list_cover site (Sum.elim ω x) (fun s => f s.1 s.2) (fun s => hl s.1 s.2)
  let a := Equiv.sigmaAssoc (fun v j => Fin (f v j).length)
  let R := a.symm.trans r
  refine ⟨R,fun e => ?_⟩
  simpa only [Equiv.apply_symm_apply,Sum.elim_inl] using hr (r.symm (.inl e))

end UV.SectorPlane
