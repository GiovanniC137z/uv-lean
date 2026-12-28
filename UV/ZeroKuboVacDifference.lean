import UV.ZeroKuboVacCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Differentiate neither the measure nor the determinant. The exact centered second difference of the cosine has a global quadratic bound at every real charge. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {m σ g R a : ℝ}
    (hr : 0<R) (ha : 0<a) (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R)
    (L q : ℝ) (X Y : Coords s n)

def observed (hr : 0<R) (a : ℝ) (X : Coords s n) := read R (fields hr a X)
def termValue (hr : 0<R) (m σ g a q : ℝ) (X : Coords s n) (k : ℕ) :=
  realPart m σ g R q (observed hr a X k)
def projectionLog (hr : 0<R) (m σ g a L q : ℝ) (X : Coords s n) :=
  logAt m σ g R L q (observed hr a X)

theorem cosine_second (t h : ℝ) :
    |cos (t+h)+cos (t-h)-2*cos t| ≤ h^2 := by
  rw [show cos (t+h)+cos (t-h)-2*cos t=-(cos t*(2*(1-cos h))) by
    rw [cos_add,cos_sub];ring,abs_neg,abs_mul,abs_of_nonneg (show 0≤2*(1-cos h) by
      linarith [cos_le_one h])]
  apply le_trans (mul_le_of_le_one_left (by linarith [cos_le_one h]) (abs_cos_le_one t))
  linarith [one_sub_sq_div_two_le_cos (x:=h)]

theorem entry_bound (m σ g a : ℝ) (k : ℕ) (P : Path k) :
    ‖termValue hr m σ g a q (X+Y) k P+termValue hr m σ g a q (X-Y) k P-
      2*termValue hr m σ g a q X k P‖ ≤ q^2*(|signed m σ g R P| *charge (fields hr a Y) P^2) := by
  have hp : charge (fields hr a (X+Y)) P =
      charge (fields hr a X) P + charge (fields hr a Y) P := by
    simp only [expand,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  have hn : charge (fields hr a (X-Y)) P =
      charge (fields hr a X) P - charge (fields hr a Y) P := by
    simp only [expand,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  simp only [termValue,realPart,observed,read,hp,hn,mul_add,mul_sub,Real.norm_eq_abs]
  rw [←mul_add,mul_left_comm 2,←mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left (cosine_second ..) (abs_nonneg _)).trans_eq (by ring)

include ha hs hg hR in
theorem variation (k : ℕ) :
    ‖contribution m σ g R L q (observed hr a (X+Y) k) +
     contribution m σ g R L q (observed hr a (X-Y) k) -
       2*contribution m σ g R L q (observed hr a X k)‖ ≤
      (q^2*(52192*total Y))*price m σ g R k := by
  let f := fun x : Coords s n => termValue hr m σ g a q x k
  have hi (x) : Integrable (f x) (words L R k) :=
    real_int hs hg hR L q (read_meas (fields hr a x) k)
  have h := marked hs hg hR L (physical_control hr ha Y) (2*k+1)
  have h₁ : Integrable (fun P => f (X+Y) P+f (X-Y) P) (words L R k) := (hi _).add (hi _)
  have h₂ : Integrable (fun P => 2*f X P) (words L R k) := (hi X).const_mul 2
  unfold contribution
  change ‖(∫ P,f (X+Y) P ∂words L R k)/_ + (∫ P,f (X-Y) P ∂words L R k)/_ -
    2*((∫ P,f X P ∂words L R k)/_)‖≤_
  rw [←mul_div_assoc,←add_div,←sub_div,←integral_add (hi _) (hi _),←integral_const_mul,
    ←integral_sub h₁ h₂]
  apply (divide_down ..).trans
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (h₁.sub h₂).norm
    (h.1.const_mul (q^2)) (entry_bound hr q X Y m σ g a k)).trans
  rw [integral_const_mul,mul_assoc (q^2) (52192*total Y)]
  exact mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)

end UV.SlabPhoton.Vacuum
