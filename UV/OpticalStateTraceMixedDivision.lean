import UV.OpticalStateTraceDivision
import UV.OpticalEndpointSingletOrders

/-! The vacuum denominator is common to all three labels. Induction on the total degree compares every proper componentwise subindex at its own three degrees. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

open Triple
open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff
variable {A A' D D' : Triple.Index → Coeff}

theorem mixed_division_eq (a : ∀ i, sum (A i) = sum (A' i))
    (d : ∀ i, sum (D i) = sum (D' i)) (h : sum (D 0) ≠ 0) (i : Triple.Index) :
    sum (divide (sum (D 0)) A D i) = sum (divide (sum (D' 0)) A' D' i) := by
  have h' : sum (D' 0) ≠ 0 := (d 0) ▸ h
  induction i using (measure Triple.total).wf.induction with
  | h i ih =>
    apply mul_left_cancel₀ h
    have p := divide_value h A D i
    have q := divide_value h' A' D' i
    have o : (∑ j : Less i,sum (D (i-j.val))*sum (divide (sum (D 0)) A D j.val)) =
        ∑ j : Less i,sum (D' (i-j.val))*sum (divide (sum (D' 0)) A' D' j.val) :=
      Finset.sum_congr rfl fun j _ => by
        rw [d (i-j.val),ih _ (total_lt j.property)]
    rw [o,a] at p
    nth_rw 1 [← d 0] at q
    exact add_right_cancel (p.trans q.symm)

theorem mixed_log_eq (d : ∀ i, sum (D i) = sum (D' i))
    (h : sum (D 0) ≠ 0) (i : Triple.Index) :
    sum (Triple.connected D i) = sum (Triple.connected D' i) := by
  rw [Triple.connected,Triple.connected,sum_scale,sum_scale]
  refine congrArg (_ * ·) (mixed_division_eq ?_ d h i)
  intro j
  rw [Triple.euler,Triple.euler,sum_scale,sum_scale,d]

end UV.OpticalMoment.StateTrace
