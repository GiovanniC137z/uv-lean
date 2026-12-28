import UV.ZeroKuboVacProfiles
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! At fixed volume and sampling depth the scalar and transverse profile squares are summable. Use both lattice tail estimates, with the zero mode deleted before taking the inverse. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R a : ℝ} (hr : 0<R) (ha : 0<a)
def tariff (R a : ℝ) (d : ℕ) (k : Mode) := gain R a k ^2 / freq R k ^ d

include hr ha
theorem tariff_sum (d : ℕ) (hd : d=1 ∨ d=2) : Summable (tariff R a d) := by
  let f := fun i : OrderedHopWinding => if i = 0 then (0:ℝ≥0∞) else
    ENNReal.ofReal (exp (-(2*a*‖orderedTorusMomentum (fun _ => 1/R) i‖))/
      ‖orderedTorusMomentum (fun _ => 1/R) i‖^d)
  have h := ordered_torus_spatial_chord_budgets (δ:=fun _ => 1/R)
    (one_div_pos.mpr hr) (fun _ => le_rfl) ha
  have hfin : (∑' i,f i) ≠ ∞ := by
    apply ne_of_lt
    rcases hd with rfl|rfl
    · simp only [f,pow_one]
      exact h.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    exact h.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hs := (ENNReal.summable_toReal hfin).comp_injective (Subtype.val_injective (p:=fun i => i≠0))
  refine hs.congr fun i => ?_
  have he : gain R a i ^2 = exp (-(2*a*freq R i)) := by
    rw [gain,←Real.exp_nat_mul];congr 1;push_cast;ring
  rw [Function.comp_apply,tariff,he]
  simp only [f,if_neg i.property]
  exact ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le (pow_nonneg (norm_nonneg _) _))

end UV.SlabPhoton.Vacuum
