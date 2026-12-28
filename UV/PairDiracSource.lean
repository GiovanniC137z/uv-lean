import UV.PairDiracCirculation
import UV.PairPlaneTime

/-! Dimensionless charged momentum k = √t p. Transfer coordinates
are signed lengths times unit vectors, so the same normalized
kernel works at zero length in any prescribed direction. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Axis := SectorPlane.UnitVector Momentum
scoped instance axes_countable : SecondCountableTopology Axis := by
  exact TopologicalSpace.secondCountableTopology_induced Axis Momentum (fun u => u.val)

abbrev Data (ι : Type) := (ι → Axis) × (ι → Axis) × (ι → ℝ)
scoped instance data_countable : SecondCountableTopology (Data ι) := by
  haveI : SecondCountableTopology (ι → Axis) := inferInstance
  haveI : SecondCountableTopology (ι → ℝ) := inferInstance
  unfold Data
  infer_instance

def pol (x : Data ι) (i : ι) := (x.1 i).val
def direction (x : Data ι) (i : ι) := (x.2.1 i).val
def lengthAt (x : Data ι) (i : ι) := x.2.2 i
def transfers (x : Data ι) (i : ι) := lengthAt x i • direction x i
def dressed (x : Data ι) (t : ℝ) (i : ι) := Real.sqrt t • transfers x i

def chargeRow (S : Finset ι) (x : Data ι) (t : ℝ) (k : Momentum) :=
  rowValue .closed (pol x) (dressed x t) S k

omit [Fintype ι] [DecidableEq ι] in
theorem transfer_length (x : Data ι) (i : ι) : ‖transfers x i‖=|lengthAt x i| := by
  rw [transfers,norm_smul,direction,(x.2.1 i).property,mul_one,Real.norm_eq_abs]

theorem closed_rows (S : Finset ι) :
    ∃ A : Data ι × ℝ → ℝ × Momentum → Spin, Uniform circulation A ∧ ∀ x t,
      Integrable (chargeRow S x t) ∧
      (∫ k,chargeRow S x t k)=
        ((Real.sqrt t)^S.card * ∏ i∈S,lengthAt x i) • (∫ p,A (x,t) p ∂circulation) := by
  have h := rooted_packet (X:=Data ι × ℝ) S (u:=fun p => pol p.1)
    (v:=fun p => direction p.1) (r:=fun p i => Real.sqrt p.2 * lengthAt p.1 i)
    (fun i => by unfold pol;fun_prop) (fun x i => (x.1.1 i).property.le)
    (fun i => by unfold lengthAt;fun_prop) (fun i => by unfold direction;fun_prop)
    (fun x i => (x.1.2.1 i).property.le)
  obtain ⟨A,hA,eA⟩ := h
  refine ⟨A,hA,fun x t => ?_⟩
  have he : dressed x t=fun i => (Real.sqrt t*lengthAt x i) • direction x i := by
    funext i;rw [dressed,transfers,smul_smul]
  unfold chargeRow
  rw [he]
  simpa only [Finset.prod_mul_distrib,Finset.prod_const] using eA (x,t)

abbrev closedMeasure := dt.prod circulation

def physicalCost (d : ℕ) (L m t : ℝ) (N : ℕ) :=
  W d L t/(2*t) * Real.exp (-(m^2)*t) * (Real.sqrt t)^N/t^2

theorem cost_eq (d : ℕ) (L m : ℝ) {t : ℝ} (ht : 0<t) (N : ℕ) :
    physicalCost d L m t N*(Real.sqrt t)^N=cost d N L m t := by
  have he : (Real.sqrt t)^N*(Real.sqrt t)^N=t^N := by
    rw [←mul_pow,Real.mul_self_sqrt ht.le]
  rw [physicalCost,cost,div_mul_eq_mul_div,mul_assoc _ ((Real.sqrt t)^N),he]
  ring

end UV.PairPlane.Diagonal
