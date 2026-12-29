import UV.MagneticConversionChannel

/-! Spin convention in the particle–antiparticle order. The three coefficients are iσ₂σ₁, iσ₂σ₂, iσ₂σ₃ and the dual triplet isolates any one Cartesian probe. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane
local notation "S" => Spatial

abbrev Spin := Fin 2×Fin 2
def pauli (i:Fin 3):Matrix (Fin 2) (Fin 2) ℂ:=
  ![!![0,1;1,0],!![0,-Complex.I;Complex.I,0],!![1,0;0,-1]] i

def triplet (i:Fin 3) (s:Spin):ℂ:=((Complex.I • pauli 1)*pauli i) s.1 s.2
def dualSpin (i:Fin 3) (s:Spin):ℂ:=conj (triplet i s)/2

theorem spin_bound (i:Fin 3) (s:Spin):‖triplet i s‖≤1:=by
  rcases s with ⟨a,b⟩
  fin_cases i <;>fin_cases a <;>fin_cases b <;>
    simp [triplet,pauli,Matrix.mul_apply,Fin.sum_univ_two]

theorem spin_extract (i j:Fin 3):
    (∑ s:Spin,triplet i s*dualSpin j s)=if i=j then 1 else 0:=by
  rw [Fintype.sum_prod_type]
  fin_cases i <;>fin_cases j <;>
    norm_num [dualSpin,triplet,pauli,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]
  ring_nf
  simp [Complex.I_sq]

abbrev relativeMeasure:Measure (S×Spin):=mom.prod Measure.count
abbrev helicityMeasure:Measure (Fin 2):=Measure.count

theorem relative_mem:MemLp (fun z:S×Spin=>tail z.1) 2 relativeMeasure:=by
  have e:MemLp (fun _:Spin=>(1:ℝ)) 2 Measure.count:=memLp_const _
  simpa only [mul_one] using (product_size tail_mem e).1


end UV.Conversion
