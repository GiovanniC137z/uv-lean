import UV.PairDiracDominator

/-! Polarization of the labelled finite variations. No linearity
of a pointwise diagonalization is assumed. The resolvent recursion
is multilinear precisely because labels are distinct. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι] {z : Line} {B : Mat J}
    {V U T : ι → Mat J} {cs : List Bool} {S : Finset ι}

theorem response_local (he : ∀ i∈S,V i=U i) :
    response z B V cs S=response z B U cs S := by
  induction cs,S using jet_induct with
  | start => simp only [response.eq_1]
  | stepper c cs S ih jf =>
    rw [response_cons,response_cons z B U,ih he]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [he i hi,jf i hi (fun j hj => he _ (Finset.mem_of_mem_erase hj))]

theorem response_linear {a : ι} {r : ℂ} (ha : a∈S)
    (he : T a=U a+r • V a) (ho : ∀ i,i≠a → T i=U i ∧ T i=V i) :
    response z B T cs S=response z B U cs S+r • response z B V cs S := by
  induction cs,S using jet_induct with
  | start S =>
    have h : S≠∅ := Finset.nonempty_iff_ne_empty.mp ⟨_,ha⟩
    simp only [response.eq_1,if_neg h,smul_zero,add_zero]
  | stepper c cs S ih jf =>
    rw [response_cons,response_cons z B U,response_cons z B V,←mul_smul_comm,
      ←mul_add,ih ha,smul_add,Finset.smul_sum]
    have h (i) (hi : i∈S) :
        T i*response z B T (c::cs) (S.erase i)=U i*response z B U (c::cs) (S.erase i)+
        r • (V i*response z B V (c::cs) (S.erase i)) := by
      by_cases hia : i=a
      · subst i
        rw [he,add_mul,smul_mul_assoc]
        have hu := response_local (V:=T) (U:=U) (B:=B) (z:=z) (cs:=c::cs) (S:=S.erase a)
          (fun i hi => (ho i (Finset.ne_of_mem_erase hi)).1)
        have hv := response_local (V:=T) (U:=V) (B:=B) (z:=z) (cs:=c::cs) (S:=S.erase a)
          (fun i hi => (ho i (Finset.ne_of_mem_erase hi)).2)
        rw [←hu,←hv]
      · rw [jf i hi (Finset.mem_erase.mpr ⟨Ne.symm hia,ha⟩),mul_add,mul_smul_comm,
          ←(ho i hia).1,←(ho i hia).2]
    rw [Finset.sum_congr rfl h,Finset.sum_add_distrib]
    congr 1
    abel

theorem response_scale (c : ι → ℂ) (S : Finset ι) (cs : List Bool) :
    response z B (fun i => c i • V i) cs S=
      (∏ i∈S,c i) • response z B V cs S := by
  induction cs,S using jet_induct with
  | start S => by_cases h : S=∅ <;> simp [response.eq_1,h]
  | stepper b cs S ih jf =>
    rw [response_cons,response_cons z B V,ih,←mul_smul_comm,smul_add,Finset.smul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [jf i hi,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.mul_prod_erase _ _ hi]

end UV.PairPlane.Diagonal
