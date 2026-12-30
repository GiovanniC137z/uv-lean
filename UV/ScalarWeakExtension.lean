import UV.ScalarWeakLimit

/-! The two linear functionals on the common domain. They agree on overlaps without any choice of extension across the axis. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate
open UV.Carrier
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E]


variable (W : Height → RawProbe)

def coefficientAction : probeDomain W →ₗ[ℂ] ℂ where
  toFun f := Classical.choose (show ∃ z, WeakValue W f z from f.property)
  map_add' f g := by
    have h (q : probeDomain W) := Classical.choose_spec (show ∃ z, WeakValue W q z from q.property)
    exact (h (f+g)).unique ((h f).add (h g))
  map_smul' c f := by
    have h (q : probeDomain W) := Classical.choose_spec (show ∃ z, WeakValue W q z from q.property)
    exact (h (c • f)).unique ((h f).smul c)

theorem coefficientAction_value (f : probeDomain W) : WeakValue W f (coefficientAction W f) :=
  Classical.choose_spec (show ∃ z, WeakValue W f z from f.property)

def signOn : jointDomain W →ₗ[ℂ] jointDomain W where
  toFun f := ⟨runningAxialTest f,jointDomain_preserved f.property⟩
  map_add' f g := Subtype.ext (axialAction.map_add f.val g.val)
  map_smul' c f := Subtype.ext (axialAction.map_smul c f.val)

def unsignedOn : jointDomain W →ₗ[ℂ] ℂ :=
  (coefficientAction W).comp (Submodule.inclusion (show jointDomain W ≤ probeDomain W from inf_le_left))

theorem unsignedOn_value (f : jointDomain W) : WeakValue W f (unsignedOn W f) :=
  coefficientAction_value W ⟨f,f.property.1⟩

theorem signOn_involution (f : jointDomain W) :
    unsignedOn W (signOn W (signOn W f)) = unsignedOn W f :=
  (unsignedOn_value W (signOn W (signOn W f))).unique
    ((unsignedOn_value W f).congr (axis_twice f).symm)

end UV.SectorPlane
