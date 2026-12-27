import UV.ZeroHeatMatrix

/-! A uniform first-order remainder of the endpoint kernels controls
both the operator and Hilbert-Schmidt derivatives. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.WilsonCharge
open scoped ComplexInnerProductSpace ComplexConjugate Topology
namespace UV.BoundedHop

variable {X I : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  (b : HilbertBasis I ℂ (Lp ℂ 2 μ))
  (E F G H : SlabKernel.Bounded X) (a : ℝ)

theorem op_difference (h : ∀ x y, E.val x y = F.val x y - G.val x y - a • H.val x y) :
    SlabKernel.operator μ E =
      SlabKernel.operator μ F - SlabKernel.operator μ G - a • SlabKernel.operator μ H := by
  have he (x : X) : SlabKernel.row μ E x =
      SlabKernel.row μ F x - SlabKernel.row μ G x - a • SlabKernel.row μ H x := by
    apply Lp.ext
    filter_upwards [SlabKernel.row_coe μ E x,SlabKernel.row_coe μ F x,
      SlabKernel.row_coe μ G x,SlabKernel.row_coe μ H x,
      Lp.coeFn_sub (SlabKernel.row μ F x - SlabKernel.row μ G x) (a • SlabKernel.row μ H x),
      Lp.coeFn_sub (SlabKernel.row μ F x) (SlabKernel.row μ G x),
      Lp.coeFn_smul a (SlabKernel.row μ H x)] with y he hf hg hh h₁ h₂ h₃
    simp only [he,h₁,Pi.sub_apply,h₂,h₃,Pi.smul_apply,hf,hg,hh,h,map_sub,
      Complex.real_smul,map_mul,Complex.conj_ofReal]
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  let T := fun L => SlabKernel.operator μ L f
  filter_upwards [SlabKernel.operator_pair_ae μ E f, SlabKernel.operator_pair_ae μ F f,
    SlabKernel.operator_pair_ae μ G f,SlabKernel.operator_pair_ae μ H f,
    Lp.coeFn_sub (T F - T G) (a • T H), Lp.coeFn_sub (T F) (T G),
    Lp.coeFn_smul a (T H)] with x hE hF hG hH h₁ h₂ h₃
  change T E x = (T F - T G - a • T H : Lp ℂ 2 μ) x
  rw [h₁,Pi.sub_apply,h₂,h₃,Pi.sub_apply,Pi.smul_apply]
  unfold T
  rw [hE,hF,hG,hH,he,inner_sub_left,inner_sub_left,← Complex.coe_smul,inner_smul_left,
    Complex.conj_ofReal,Complex.real_smul]

theorem table_difference (h : ∀ x y, E.val x y = F.val x y - G.val x y - a • H.val x y) :
    table μ b E = table μ b F - table μ b G - a • table μ b H := by
  ext p : 1
  rcases p with ⟨i,j⟩
  change ⟪b i,SlabKernel.operator μ E (b j)⟫ = ⟪b i,SlabKernel.operator μ F (b j)⟫ -
    ⟪b i,SlabKernel.operator μ G (b j)⟫ - a • ⟪b i,SlabKernel.operator μ H (b j)⟫
  rw [op_difference μ E F G H a h,ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,inner_sub_right,inner_sub_right,← Complex.coe_smul,
    inner_smul_right,Complex.real_smul]

theorem differentiate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : SlabKernel.Bounded X → V) (B : ℝ) (hT : ∀ K, ‖T K‖ ≤ K.bound * B)
    (hs : ∀ (P Q R S : SlabKernel.Bounded X) (a : ℝ),
      (∀ x y, P.val x y = Q.val x y - R.val x y - a • S.val x y) →
      T P = T Q - T R - a • T S)
    (K : ℝ → SlabKernel.Bounded X) (D : SlabKernel.Bounded X)
    (e C : ℝ) (hC : 0 ≤ C) (h : ∀ a x y, ‖(K (e+a)).val x y - (K e).val x y -
      a • D.val x y‖ ≤ C * ‖a‖^2) :
    HasDerivAt (fun t => T (K t)) (T D) e := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsBigO.trans_isLittleO _ (Asymptotics.isLittleO_pow_id (by decide : 1<2))
  refine Asymptotics.IsBigO.of_bound (C*B) (Eventually.of_forall fun a => ?_)
  let P : SlabKernel.Bounded X := {
    val := fun x y => (K (e+a)).val x y - (K e).val x y - a • D.val x y
    measurable := ((K (e+a)).measurable.sub (K e).measurable).sub
      (measurable_const.smul D.measurable)
    bound := C * ‖a‖^2
    nonneg := by positivity
    bounded := h a }
  have hu := hT P
  rw [hs P (K (e+a)) (K e) D a (fun _ _ => rfl)] at hu
  simpa only [P,norm_pow,mul_assoc,mul_comm,mul_left_comm] using hu

end UV.BoundedHop