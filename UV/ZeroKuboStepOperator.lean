import UV.ZeroKuboSensor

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
