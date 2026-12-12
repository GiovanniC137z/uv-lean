import UV.PhysicalHoppingLog
import UV.PhysicalHoppingCharacter

/-! Label complete internal photon pairs before choosing their owners or
their interval placements. The two marks of a pair use opposite frequencies
and opposite spatial momenta, even if they belong to the same loop. -/

noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath

def photonMark (kind : OrderedPhotonKind) (ij : Fin 3 × Fin 3) (p : ℝ × Spatial)
    (o : Bool) : ElectricMark :=
  ⟨if o then p.1 else -p.1,if o then p.2 else -p.2,
   match kind with
   | .transverse => .spatial (spectralMarkSpatialUnit (if o then ij.1 else ij.2))
   | .coulomb => .density⟩

theorem photonMark_borel {Q : Type*} [MeasurableSpace Q]
    (kind : OrderedPhotonKind) (ij : Fin 3 × Fin 3) {p : Q → ℝ × Spatial}
    (hp : Measurable p) (o : Bool) : ElectricMark.borel (fun q => photonMark kind ij (p q) o) := by
  refine ⟨?_,?_,?_⟩
  · cases o
    · exact (measurable_fst.comp hp).neg
    · exact measurable_fst.comp hp
  · cases o
    · exact (measurable_snd.comp hp).neg
    · exact measurable_snd.comp hp
  · cases kind
    · exact Or.inr ⟨fun _ => spectralMarkSpatialUnit (if o then ij.1 else ij.2),
        measurable_const,fun _ => rfl⟩
    · exact Or.inl (fun _ => rfl)

def endReadout (a : ℝ) (mk : ElectricMark) := Real.exp (-a*‖mk.momentum‖) * min 1 mk.routingRadius

/-- The two routed endpoint factors and the original denominator give
precisely the weight used by the continuum integrand. In particular the
Coulomb propagator here has no carrier-frequency denominator. -/
theorem photonMark_softLine (kind : OrderedPhotonKind) (ij : Fin 3 × Fin 3)
    (a : ℝ) (p : OSFourSpace) :
    (∏ o, endReadout a (photonMark kind ij (orderedPhotonChart p) o)) /
      (match kind with
        | .transverse => (p 0)^2 + ‖(orderedPhotonChart p).2‖^2
        | .coulomb => ‖(orderedPhotonChart p).2‖^2) = kind.softLine a p := by
  cases kind <;> simp only [Fintype.prod_bool,endReadout,photonMark,if_true,Bool.false_eq_true,if_false,
    ElectricMark.routingRadius,ordered_photon_chart_time,norm_neg,neg_sq,OrderedPhotonKind.softLine,
    orderedTransverseEnvelope,←sq]
  all_goals rw [mul_pow, sq (Real.exp _), ←Real.exp_add, show -a*‖(orderedPhotonChart p).2‖ + -a*‖(orderedPhotonChart p).2‖ =
    -(2*a*‖(orderedPhotonChart p).2‖) by ring]

variable {V E U : Type*} {d : V → ℕ}
  (owner : ((v : V) × Fin (d v)) ≃ (E × Bool) ⊕ U)
  (kind : E → OrderedPhotonKind) (ij : E → Fin 3 × Fin 3) (ext : U → ElectricMark)

def ownersAt (p : E → ℝ × Spatial) (v : V) (i : Fin (d v)) :=
  Sum.elim (fun h => photonMark (kind h.1) (ij h.1) (p h.1) h.2) ext (owner ⟨v,i⟩)

theorem ownersAt_borel {Q : Type*} [MeasurableSpace Q] {p : Q → E → ℝ × Spatial}
    (hp : ∀ e, Measurable (p · e)) (v : V) (i : Fin (d v)) :
    ElectricMark.borel (fun q => ownersAt owner kind ij ext (p q) v i) := by
  unfold ownersAt
  cases owner ⟨v,i⟩ with
  | inl e => exact photonMark_borel _ _ (hp e.1) _
  | inr u =>
    simp only [Sum.elim_inr]
    refine ⟨measurable_const,measurable_const,?_⟩
    cases h : (ext u).polarization with
    | density => exact Or.inl (fun _ => h)
    | spatial e => exact Or.inr ⟨fun _ => e,measurable_const,fun _ => h⟩

abbrev ScalarProbes (ext : U → ElectricMark) := {u // (ext u).isScalar}

def ownersEquiv (p : E → ℝ × Spatial) :
    ScalarLabels (ownersAt owner kind ij ext p) ≃ HoppingScalarEnd kind ⊕ ScalarProbes ext :=
  let L := ownersAt owner kind ij ext p
  let I := fun i : ((v : V) × Fin (d v)) => (L i.1 i.2).isScalar
  let J : E × Bool ⊕ U → Prop := Sum.elim (fun e => kind e.1 = .coulomb) (fun u => (ext u).isScalar)
  let a : ScalarLabels L ≃ {i // I i} :=
    ⟨fun i => ⟨⟨i.1,i.2⟩,i.2.2⟩,fun i => ⟨i.1.1,⟨i.1.2,i.2⟩⟩,fun _ => rfl,fun _ => rfl⟩
  let b : {i // I i} ≃ {j // J j} := owner.subtypeEquiv (by
    rintro ⟨v,i⟩
    simp only [I,L,ownersAt,J]
    cases owner ⟨v,i⟩ with
    | inl e => cases h : kind e.1 <;> simp [ElectricMark.isScalar,photonMark,h]
    | inr => rfl)
  ((a.trans b).trans Equiv.subtypeSum).trans (Equiv.sumCongr
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun e => kind e=.coulomb)) (Equiv.refl _))

theorem ownersEquiv_frequency (p : E → ℝ × Spatial) (e : HoppingScalarEnd kind) :
    let i := (ownersEquiv owner kind ij ext p).symm (.inl e)
    (ownersAt owner kind ij ext p i.1 i.2).frequency = if e.2 then (p e.1).1 else -(p e.1).1 := by
  let k : E × Bool ⊕ U := .inl (e.1,e.2)
  change (ownersAt owner kind ij ext p (owner.symm k).1 (owner.symm k).2).frequency = _
  unfold ownersAt
  rw [Sigma.eta,Equiv.apply_symm_apply]
  rfl

end UV.SectorPlane.OrderedTwoBandPath
