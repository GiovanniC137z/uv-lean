import UV.PairDiracMultilinear

/-! An arbitrary complex Fourier direction splits into two real
Hermitian directions at the same background. This permits
individual traveling waves as well as paired standing waves. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι] {B : Mat J}
    {V U T : ι → Mat J} {S : Finset ι}

def cosPart (A : Mat J) := (1/2:ℂ) • (A+star A)
def sinPart (A : Mat J) := (-Complex.I/2) • (A-star A)

omit [Fintype J] [DecidableEq J] in
theorem cos_hermitian (A : Mat J) : IsHermitian (cosPart A) := by
  change star (cosPart A)=_
  simp only [cosPart,star_smul,star_add,star_star,Complex.star_def,map_div₀,map_one,map_ofNat]
  rw [add_comm]

omit [Fintype J] [DecidableEq J] in
theorem sin_hermitian (A : Mat J) : IsHermitian (sinPart A) := by
  change star (sinPart A)=_
  rw [sinPart,star_smul,star_sub,star_star,Complex.star_def,map_div₀,map_neg,conj_I,
    map_ofNat,neg_neg,neg_div,neg_smul,←smul_neg,neg_sub]

omit [Fintype J] [DecidableEq J] in
theorem polar_decompose (A : Mat J) : A=cosPart A+Complex.I • sinPart A := by
  rw [cosPart,sinPart,smul_smul,show Complex.I*(-Complex.I/2)=(1/2:ℂ) by
    rw [←mul_div_assoc,mul_neg,I_mul_I,neg_neg],←smul_add,show A+star A+(A-star A)=A+A by abel,
    ←two_smul ℂ,smul_smul]
  norm_num

variable [Nonempty J] (D : Rule) (h : IsHermitian B)
include h

theorem coefficient_linear {a : ι} {r : ℂ} (ha : a∈S)
    (he : T a=U a+r • V a) (ho : ∀ i,i≠a → T i=U i ∧ T i=V i) :
    coefficient D B T S=coefficient D B U S+r • coefficient D B V S := by
  have hs : S≠∅ := Finset.nonempty_iff_ne_empty.mp ⟨_,ha⟩
  have eq (s : Bool) : (∫ w,part D s B T S w)=(∫ w,part D s B U S w)+
      r • (∫ w,part D s B V S w) := by
    rw [←integral_smul,←integral_add (part_int D h U S s) (show Integrable (fun w => r • part D s B V S w) from (part_int D h V S s).smul r)]
    apply integral_congr_ae
    filter_upwards with w
    simp only [part,if_neg hs,sub_zero,response_linear ha he ho,smul_add]
    rw [smul_comm]
  simp only [coefficient,if_neg hs,zero_add,eq]
  rw [add_sub_add_comm,←smul_sub,smul_add,smul_comm]

theorem polarization {a : ι} (ha : a∈S) :
    coefficient D B V S=coefficient D B (Function.update V a (cosPart (V a))) S+
      Complex.I • coefficient D B (Function.update V a (sinPart (V a))) S := by
  exact coefficient_linear D h ha (by
    rw [Function.update_self,Function.update_self,←polar_decompose])
    (fun i hi => by simp [Function.update_of_ne hi])

omit h [Nonempty J] in
theorem coefficient_scale (c : ι → ℂ) (hs : S≠∅) :
    coefficient D B (fun i => c i • V i) S=(∏ i∈S,c i) • coefficient D B V S := by
  have eq (s) (w) : part D s B (fun i => c i • V i) S w=(∏ i∈S,c i) • part D s B V S w := by
    simp only [part,if_neg hs,sub_zero,response_scale]
    rw [smul_comm]
  simp only [coefficient,if_neg hs,zero_add,eq,integral_smul]
  rw [←smul_sub,smul_comm]

end UV.PairPlane.Diagonal
