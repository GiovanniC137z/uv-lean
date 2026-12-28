import UV.OpticalEndpointCoefficient
import UV.OpticalEndpointRotation
import UV.PairDiracRepairElectric

/-! Normalization uses the actual constant term of the same denominator. Ordinary division and the logarithmic derivative give tested coefficients and the connected vacuum. The calculation uses no analytic expansion in the hopping strength. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)

open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

def logarithm (D : ℕ→Coeff) (n : ℕ) :=
  FixedShell.Coeff.scale (((n+1:ℕ):ℂ)⁻¹) (quotient (sum (D 0)) (derivative D) D n)

theorem connected_recursion {D A : ℕ→Coeff} (d : ∀ n,Good (D n)) (a : ∀ n,Good (A n))
    (nz : sum (D 0) ≠ 0) (n : ℕ) :
    let c:=sum (D 0)
    let Q:=quotient c A D
    let W:=quotient c (derivative D) D
    Good (Q n) ∧ Good (W n) ∧ Good (logarithm D n) ∧
    c * sum (Q n) + (∑ i : Fin n,sum (D (n-i.val))*sum (Q i.val)) = sum (A n) ∧
    c * sum (W n) + (∑ i : Fin n,sum (D (n-i.val))*sum (W i.val)) = ((n+1:ℕ):ℂ)*sum (D (n+1)) ∧
    ((n+1:ℕ):ℂ)*sum (logarithm D n) = sum (W n) := by
  intro c Q W
  have w:=quotient_good c (A:=derivative D) (fun k=>good_scale _ (d (k+1))) d n
  refine ⟨quotient_good c a d n,w,good_scale _ w,quotient_value nz A D n,?_,?_⟩
  · exact (quotient_value nz (derivative D) D n).trans (sum_scale _ _)
  have hn : ((n+1:ℕ):ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero n
  rw [logarithm,sum_scale,←mul_assoc,mul_inv_cancel₀ hn,one_mul]

inductive Polynomial (T : ℕ→Coeff) : Coeff→Prop where
  | input (n : ℕ) : Polynomial T (T n)
  | constant (z : ℂ) : Polynomial T [FixedShell.Term.constant z]
  | plus {a b} (h : Polynomial T a) (k : Polynomial T b) : Polynomial T (a++b)
  | product {a b} (h : Polynomial T a) (k : Polynomial T b) : Polynomial T (times a b)

theorem finite_subtraction {T : ℕ→Coeff} (h : ∀ n,Good (T n)) {A : Coeff}
    (p : Polynomial T A) : Good A ∧ ‖sum A‖≤FixedShell.Coeff.weight A := by
  refine ⟨?_,abs_sum A⟩
  induction p with
  | input n => exact h n
  | constant z => exact singleton (FixedShell.Term.good_const z)
  | plus _ _ u v => exact append u v
  | product _ _ u v => exact good_times u v

theorem seam_calibrated_joint (N : ℕ) {v w : ℤ→RadialL2} (v0 : packet v) (w0 : packet w)
    (vac tested : M.Orders) (nz : sum (M.coefficients N v w vac 0) ≠ 0) (n : ℕ) :
    let D := M.coefficients N v w vac
    let A := M.coefficients N v w tested
    let c := sum (D 0)
    let Q := quotient c A D
    Good (D n) ∧ Good (A n) ∧ Good (Q n) ∧ Good (logarithm D n) ∧
      ‖sum (Q n)‖≤FixedShell.Coeff.weight (Q n) ∧ ‖sum (logarithm D n)‖≤FixedShell.Coeff.weight (logarithm D n) ∧
      c*sum (Q n)+(∑ i : Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
      ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  intro D A c Q
  have d:=M.coefficient_good N v0 w0 vac
  have a:=M.coefficient_good N v0 w0 tested
  obtain ⟨q,_,g,r,_⟩:=connected_recursion d a nz n
  exact ⟨d _,a _,q,g,abs_sum _,abs_sum _,r,
    fun _ p=>finite_subtraction (fun i=> (connected_recursion d a nz i).1) p⟩

end Model

end UV.OpticalMoment
