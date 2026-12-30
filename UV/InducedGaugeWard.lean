import UV.InducedGaugeBlock

/-! The first variation of the conjugated sampled operator itself.
The regulator follows the charged variables. -/
noncomputable section
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace UV.SoftMass.Vertex
open Torus

variable {K : Type} [Fintype K] [DecidableEq K]

def X (p : K → DiracMomentum) (e : ℝ) (u : K → K → DiracMomentum) :=
  pack (fun a b => generator e (p a-p b) (u a b))

def transverseField (p : K → DiracMomentum) (u : K → K → DiracMomentum) :=
  pack (fun a b => diracSlash (across (p a-p b) (u a b)))

def bare (p : K → DiracMomentum) (L m e : ℝ) (u : K → K → DiracMomentum) (s : ℂ) :=
  exp ℂ (s • X p e u) * induced p L m e (s • transverseField p u) *
    exp ℂ (s • (-X p e u))

theorem bare_eq (p : K → DiracMomentum) (L m e : ℝ) (u : K → K → DiracMomentum) :
    bare p L m e u = restore (X p e u) (D p m)
      ((Complex.I*e) • (P p L*transverseField p u*P p L)) := by
  funext s
  rw [bare,induced,mul_smul_comm,smul_mul_assoc,smul_comm (Complex.I*e) s,restore]

theorem bare_det (p : K → DiracMomentum) (L m e : ℝ) (u : K → K → DiracMomentum) (s : ℂ) :
    (bare p L m e u s).det = (induced p L m e (s • transverseField p u)).det := by
  rw [bare_eq,restore_det,induced,mul_smul_comm,smul_mul_assoc,smul_comm (Complex.I*e) s]

theorem first_variation (p : K → DiracMomentum) (L m e : ℝ) (u : K → K → DiracMomentum) :
    HasDerivAt (bare p L m e u)
      ((Complex.I*e) • pack (fun a b => symbol L (p b) (p a-p b) (u a b))) 0 := by
  rw [bare_eq]
  refine (restore_deriv _ _ _).congr_deriv ?_
  rw [X,D,transverseField,pack_mul_local,local_mul_pack,P_pack]
  ext ⟨a,i⟩ ⟨b,j⟩
  exact congrArg (fun A : DiracMatrix => A i j) (project_block L m e (p a) (p b) (u a b))

theorem ward (L m : ℝ) (k q : DiracMomentum) (hq : q ≠ 0) :
    Complex.I • (∑ b, (q b:ℂ) • symbol L k q (unitAxis b).val) =
      freeDiracSymbol m (k+q)-freeDiracSymbol m k := by
  rw [sum_columns,contraction L m k q hq]

end UV.SoftMass.Vertex
