import UV.HeatLinkCoverRemainder

/-! The integral against the remainder converges absolutely at every row and recovers the resolvent up to the identity term on every L² input. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
namespace Kernel
variable (K : Kernel μ)
variable [SFinite μ]
variable (h : K.Anti) {v : ℝ} (hv : 0 < v)

omit [SFinite μ] in
theorem pairing {k : X → ℂ} {r : Lp ℂ 2 μ}
    (e : k =ᵐ[μ] fun y => conj (r y)) (f : Lp ℂ 2 μ) :
    Integrable (fun y => k y*f y) μ ∧ (∫ y,k y*f y ∂μ) = inner ℂ r f := by
  have s : (fun y => inner ℂ (r y) (f y)) =ᵐ[μ] fun y => k y*f y := by
    filter_upwards [e] with y hy
    simp [RCLike.inner_apply,hy,mul_comm]
  exact ⟨(L2.integrable_inner (𝕜:=ℂ) r f).congr s,
    (integral_congr_ae s.symm).trans (L2.inner_def r f).symm⟩

theorem rest_int (f : Lp ℂ 2 μ) (x : X) :
    Integrable (fun y => K.rest h hv x y * f y) μ := by
  obtain ⟨r,p,_⟩ := K.rest_coe h hv x
  exact (pairing p f).1

theorem action (f : Lp ℂ 2 μ) :
    (K.inv h hv f : X → ℂ) =ᵐ[μ] fun x =>
      (v⁻¹:ℝ) • f x + ∫ y,K.rest h hv x y * f y ∂μ := by
  let g := K.inv h hv (K.op f)
  have r : K.inv h hv f =
      v⁻¹ • f + (-(v⁻¹^2) • K.op f + v⁻¹^2 • K.op g) := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (congrArg (fun A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => A f) (K.split_inv h hv))
  rw [r]
  filter_upwards [Lp.coeFn_add (v⁻¹ • f) (-(v⁻¹^2) • K.op f + v⁻¹^2 • K.op g),
    Lp.coeFn_add (-(v⁻¹^2) • K.op f) (v⁻¹^2 • K.op g),Lp.coeFn_smul v⁻¹ f,
    Lp.coeFn_smul (-(v⁻¹^2)) (K.op f),Lp.coeFn_smul (v⁻¹^2) (K.op g),
    K.op_coe f,K.op_coe g] with x hx hy ha hb hc hf hg
  obtain ⟨r,p,q⟩ := K.rest_coe h hv x
  simp only [hx,hy,ha,hb,hc,hf,hg,Pi.add_apply,Pi.smul_apply,(pairing p f).2,q,
    Complex.real_smul,Complex.ofReal_neg,g]
  ring

end Kernel

end UV.SlabPhoton.Cover
