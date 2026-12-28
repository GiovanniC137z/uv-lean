import UV.ZeroHeatRestore
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Finite measurable cells on the physical measure. No lower bound on the cell masses is needed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


variable {X I : Type} [MeasurableSpace X]

structure Labelling (X I : Type) [MeasurableSpace X] where
  site : X → I
  measurable : ∀ i, MeasurableSet {x | site x = i}

variable (μ : Measure X) [IsFiniteMeasure μ] (q : Labelling X I)
def sensor (i : I) : Lp ℂ 2 μ :=
  indicatorConstLp 2 (q.measurable i) (measure_ne_top μ _) (1:ℂ)

def weight (i : I) := μ.real {x | q.site x=i}

theorem sensor_read (i : I) (f : Lp ℂ 2 μ) :
    ⟪sensor μ q i,f⟫ = ∫ x in {x | q.site x=i},f x ∂μ := by
  rw [sensor,L2.inner_indicatorConstLp_one]

omit [IsFiniteMeasure μ] in
theorem finite_coe (v : I → Lp ℂ 2 μ) (s : Finset I) :
    ∀ᵐ x ∂μ,(∑ i∈s, v i : Lp ℂ 2 μ) x = ∑ i∈s,v i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact Lp.coeFn_zero ℂ 2 μ
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (v a) (∑ i∈s,v i),ih] with x hx hi
    rw [hx,Pi.add_apply,hi]

variable [Fintype I]
def packet (z : I → ℂ) : Lp ℂ 2 μ := ∑ i,z i • sensor μ q i

theorem packet_coe (z : I → ℂ) : ∀ᵐ x ∂μ,packet μ q z x=z (q.site x) := by
  classical
  have hs (i : I) : ∀ᵐ x ∂μ, (z i • sensor μ q i : Lp ℂ 2 μ) x =
      if q.site x=i then z i else 0 := by
    have h : ⇑(sensor μ q i) =ᵐ[μ] {x | q.site x=i}.indicator (fun _ => (1:ℂ)) :=
      indicatorConstLp_coeFn
    filter_upwards [h,Lp.coeFn_smul (z i) (sensor μ q i)] with x hx hy
    rw [hy,Pi.smul_apply,hx,smul_eq_mul]
    by_cases he : q.site x=i <;> simp [indicator,he]
  filter_upwards [finite_coe μ (fun i => z i • sensor μ q i) Finset.univ,
    ae_all_iff.mpr hs] with x hx h
  unfold packet
  rw [hx]
  simp only [h,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem packet_read (z : I → ℂ) (i : I) :
    ⟪sensor μ q i,packet μ q z⟫ = (weight μ q i:ℂ) * z i := by
  rw [sensor_read]
  have h : (∫ x in {x | q.site x=i},packet μ q z x ∂μ) =
      ∫ _ in {x | q.site x=i},z i ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (packet_coe μ q z),ae_restrict_mem (q.measurable i)]
      with x hx hi
    rw [hx,show q.site x=i from hi]
  rw [h,setIntegral_const,Complex.real_smul,weight]

end UV.SlabPhoton.Cells
