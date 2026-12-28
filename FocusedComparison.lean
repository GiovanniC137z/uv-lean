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

theorem finite_coe (v : I → Lp ℂ 2 μ) (s : Finset I) :
    ∀ᵐ x ∂μ,(∑ i∈s, v i : Lp ℂ 2 μ) x = ∑ i∈s,v i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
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

end

/-! The row of a finite-valued spin kernel is an actual L² packet. The resulting finite rank decomposition is an identity of continuous operators. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


variable {X I : Type} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] (q : Labelling X I)

theorem row_read (K : SlabKernel.Bounded X) (M : Matrix I I ℂ)
    (hv : ∀ x y,K.val x y=M (q.site x) (q.site y)) (x : X) :
    SlabKernel.row μ K x = packet μ q (fun j => conj (M (q.site x) j)) := by
  apply Lp.ext
  filter_upwards [SlabKernel.row_coe μ K x,packet_coe μ q (fun j => conj (M (q.site x) j))]
    with y hy he
  rw [hy,he,hv]

theorem row_integral (K : SlabKernel.Bounded X) (M : Matrix I I ℂ)
    (hv : ∀ x y,K.val x y=M (q.site x) (q.site y)) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ,SlabKernel.operator μ K f x =
      ∑ j,M (q.site x) j*⟪sensor μ q j,f⟫ := by
  filter_upwards [SlabKernel.operator_pair_ae μ K f] with x hx
  rw [hx,row_read μ q K M hv,packet,sum_inner]
  simp only [inner_smul_left,starRingEnd_apply,star_star]

def column (M : Matrix I I ℂ) (m : ℝ) (j : I) :=
  packet μ q (fun i => -((m:ℂ)⁻¹*M i j))

theorem step_action (K : SlabKernel.Bounded X) (M : Matrix I I ℂ)
    (hv : ∀ x y,K.val x y=M (q.site x) (q.site y)) (m : ℝ) (f : Lp ℂ 2 μ) :
    nuclearOperator (sensor μ q) (column μ q M m) f =
      (-((m:ℂ)⁻¹)) • SlabKernel.operator μ K f := by
  let h := fun j => ⟪sensor μ q j,f⟫
  let v : I → Lp ℂ 2 μ := fun j => h j • column μ q M m j
  have he : nuclearOperator (sensor μ q) (column μ q M m) f = ∑ j,v j := by
    simp only [nuclearOperator,tsum_fintype,ContinuousLinearMap.sum_apply,
      nuclear_rank_one_apply,v,h]
  rw [he]
  apply Lp.ext
  have hy (j : I) : ∀ᵐ x ∂μ, v j x=h j*(-((m:ℂ)⁻¹*M (q.site x) j)) := by
    filter_upwards [Lp.coeFn_smul (h j) (column μ q M m j),
      packet_coe μ q (fun i => -((m:ℂ)⁻¹*M i j))] with x hx hk
    unfold v
    rw [hx,Pi.smul_apply,smul_eq_mul,column,hk]
  filter_upwards [finite_coe μ v Finset.univ,ae_all_iff.mpr hy,
    Lp.coeFn_smul (-(m:ℂ)⁻¹) (SlabKernel.operator μ K f),row_integral μ q K M hv f]
    with x hx hj hs hr
  rw [hx,hs,Pi.smul_apply,smul_eq_mul,hr,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hj];unfold h;ring

end UV.SlabPhoton.Cells

end

/-! Sylvester's identity converts arbitrary cell masses, including zero, into symmetric square-root weights without an inverse. Vanishing chiral diagonal restores the ordinary determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


open Matrix UV.WilsonCharge UV.CellSpectrum
variable {X I J : Type} [MeasurableSpace X] [Fintype I] [DecidableEq I]
    (μ : Measure X) [IsFiniteMeasure μ] (q : Labelling X I)
    (M : Matrix I I ℂ) (m : ℝ) (r : I → ℝ)

def weightedData : Matrix I I ℂ :=
  Matrix.of fun i j => (r i:ℂ)*(r j:ℂ)*(m:ℂ)⁻¹*M i j

theorem determinant_mass (hr : ∀ i,r i^2=weight μ q i) :
    schurNuclearDet (sensor μ q) (column μ q M m) =
      (1+weightedData M m r).det := by
  let C := diagonal (fun i => (r i:ℂ))
  let B := Matrix.of (fun i j => (r i:ℂ)*(m:ℂ)⁻¹*M i j)
  have h : weightedData M m r=B*C := by
    ext i j
    simp only [B,C,weightedData,of_apply,mul_diagonal]
    ring
  rw [h,det_one_add_mul_comm,schur_det_principal_minors,schurNuclearDet,tsum_fintype]
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.submatrix_apply,column,packet_read,C,B,diagonal_mul,of_apply,←hr,
    Complex.ofReal_pow]
  ring

variable [DecidableEq J] (d : HilbertBasis J ℂ (Lp ℂ 2 μ))
def traceData (K : SlabKernel.Bounded X) : TraceKernel J :=
  (0,(m:ℂ)⁻¹ • table μ d K)

omit [DecidableEq J] in
theorem trace_entry (K : SlabKernel.Bounded X) (i j : J) :
    matrixEntry (traceData μ m d K).2 i j =
      (m:ℂ)⁻¹ * ⟪d i,SlabKernel.operator μ K (d j)⟫ := rfl

theorem determinant_step (hr : ∀ i,r i^2=weight μ q i)
    (K : SlabKernel.Bounded X) (hv : ∀ x y,K.val x y=M (q.site x) (q.site y))
    (hd : ∀ i,⟪d i,SlabKernel.operator μ K (d i)⟫ = 0) :
    restoredHS (traceData μ m d K) = (1+weightedData M m r).det := by
  rw [←determinant_mass μ q M m r hr]
  apply det_table_eq d _ _ (summable_fintype _) _ rfl
  · intro i j
    rw [trace_entry,step_action μ q K M hv,inner_smul_right,neg_mul,neg_neg]
  intro i
  rw [trace_entry,hd,mul_zero]

end UV.SlabPhoton.Cells

end

/-! Uniform kernel error on a fixed torus controls the entire infinite Hilbert matrix. No uniformity of this continuity estimate in the period is needed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


open UV.WilsonCharge
variable {X J : Type} [MeasurableSpace X] [Countable J]
    (μ : Measure X) [IsFiniteMeasure μ] (m : ℝ) (d : HilbertBasis J ℂ (Lp ℂ 2 μ))

theorem operator_table_close (K L : SlabKernel.Bounded X)
    {c : ℝ} (hc : 0≤c) (h : ∀ x y,‖K.val x y-L.val x y‖≤c) :
    dist (table μ d K) (table μ d L) ≤ c * μ.real univ := by
  let E : SlabKernel.Bounded X := {
    val := fun x y => K.val x y-L.val x y
    measurable := K.measurable.sub L.measurable
    bound := c
    nonneg := hc
    bounded := h }
  have he := table_difference μ d E K L L 0 (fun x y => by
    simp only [E,zero_smul,sub_zero])
  rw [zero_smul,sub_zero] at he
  rw [dist_eq_norm,← he]
  exact table_bound μ d E

theorem table_limit {α : Type} {l : Filter α}
    (K : α → SlabKernel.Bounded X) (L : SlabKernel.Bounded X)
    (h : ∀ c : ℝ, 0<c → ∀ᶠ t in l,∀ x y,‖(K t).val x y-L.val x y‖≤c) :
    Tendsto (fun t => table μ d (K t)) l (𝓝 (table μ d L)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let c := ε/(1+μ.real univ)
  have hp : 0 < c := by unfold c;positivity
  filter_upwards [h c hp] with t ht
  apply (operator_table_close μ d (K t) L hp.le ht).trans_lt
  have hh : c*(1+μ.real univ)=ε := div_mul_cancel₀ _ (by positivity)
  linarith

theorem restored_limit [DecidableEq J] {α : Type} {l : Filter α}
    (K : α → SlabKernel.Bounded X) (L : SlabKernel.Bounded X)
    (h : ∀ c : ℝ, 0<c → ∀ᶠ t in l,∀ x y,‖(K t).val x y-L.val x y‖≤c) :
    Tendsto (fun t => restoredHS (traceData μ m d (K t))) l (𝓝 (restoredHS (traceData μ m d L))) := by
  simp only [restoredHS,traceData,Complex.exp_zero,one_mul]
  exact (hs_det_continuous.tendsto _).comp ((table_limit μ d K L h).const_smul _)

end UV.SlabPhoton.Cells

end

