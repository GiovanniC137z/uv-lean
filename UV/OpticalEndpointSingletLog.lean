import UV.OpticalEndpointSingletDivision

/-! The Euler derivative determines each positive tridegree of the connected vacuum logarithm. All quotient and connected products retain finite absolute mass. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff
namespace Triple

def euler (D : Index→Coeff) (a : Index) := FixedShell.Coeff.scale (total a:ℂ) (D a)

def connected (D : Index→Coeff) (a : Index) :=
  FixedShell.Coeff.scale (total a:ℂ)⁻¹ (divide (sum (D 0)) (euler D) D a)

theorem connected_good {D : Index→Coeff} (h : ∀ a,Good (D a)) (a : Index) :
    Good (connected D a) :=
  good_scale _ (divide_good _ (fun i=>good_scale _ (h i)) h a)

theorem constant_vanishes (D : Index→Coeff) : sum (connected D 0)=0 := by
  rw [connected,sum_scale]
  simp [total]

theorem leading_zero {D : Index→Coeff} (h : sum (D 0)≠0) :
    sum (divide (sum (D 0)) (euler D) D 0)=0 := by
  have g:=divide_value h (euler D) D 0
  have i : IsEmpty (Less 0) := ⟨fun j=>Nat.not_lt_zero (total j.val) (total_lt j.property)⟩
  letI:=i
  rw [Fintype.sum_empty,add_zero,euler,sum_scale] at g
  simp only [show total 0=0 from rfl,Nat.cast_zero,zero_mul] at g
  exact (mul_eq_zero.mp g).resolve_left h

theorem euler_connected {D : Index→Coeff} (h : sum (D 0)≠0) (a : Index) :
    (total a:ℂ)*sum (connected D a)=sum (divide (sum (D 0)) (euler D) D a) := by
  by_cases e : a=0
  · rw [e,constant_vanishes,leading_zero h,mul_zero]
  · have q : (total a:ℂ)≠0:=by exact_mod_cast (total_pos e).ne'
    rw [connected,sum_scale,mul_inv_cancel_left₀ q]

theorem connected_value {D : Index→Coeff} (h : sum (D 0)≠0) (a : Index) :
    sum (D 0)*((total a:ℂ)*sum (connected D a)) +
      (∑ j : Less a,sum (D (a-j.val))*((total j.val:ℂ)*sum (connected D j.val))) =
        (total a:ℂ)*sum (D a) := by
  simp_rw [euler_connected h]
  rw [divide_value h,euler,sum_scale]

inductive Composite (Q : Index→Coeff) : Coeff→Prop where
  | source (a : Index) : Composite Q (Q a)
  | constant (z : ℂ) : Composite Q [FixedShell.Term.constant z]
  | add {u v} (a : Composite Q u) (b : Composite Q v) : Composite Q (u++v)
  | multiply {u v} (a : Composite Q u) (b : Composite Q v) : Composite Q (times u v)

theorem subtractions {Q : Index→Coeff} (h : ∀ a,Good (Q a)) {R : Coeff} (p : Composite Q R) :
    Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  refine ⟨?_,abs_sum _⟩
  induction p with
  | source a=>exact h a
  | constant z=>exact singleton (FixedShell.Term.good_const z)
  | add _ _ u v=>exact append u v
  | multiply _ _ u v=>exact good_times u v

end Triple

end UV.OpticalMoment
