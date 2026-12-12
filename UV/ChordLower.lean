import UV.ChordMass

noncomputable section
namespace UV.RelativeSoft
open Filter MeasureTheory Set Real Matrix UV.HeatLinkMarks UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ENNReal Topology ComplexConjugate Matrix.Norms.L2Operator


namespace Chiral
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

theorem lower {m U : ℝ} (hm : 0<m) {X T Y G : Mat} (ht : Tᴴ = -T) (hy : Yᴴ = -Y)
    (hg : G*G=1) (ot : G*T*G= -T) (oy : G*Y*G= -Y)
    (fact : X*shift m T = Y) (b : squareSum Y ≤ U) :
    0 < (1+X).det.re ∧ (1+X).det.im=0 ∧
    exp (-(1/2+(1+√U*m⁻¹)^2)*(m⁻¹^2*U)) ≤ ‖regularizedDet X‖ := by
  let D := shift m T
  let H := shift m (T+Y)
  have hs : (T+Y)ᴴ = -(T+Y) := by rw [conjTranspose_add,hy,ht,neg_add]
  have ho : G*(T+Y)*G= -(T+Y) := by rw [mul_add,add_mul,oy,ot,neg_add]
  have fac : (1+X)*D = H := by rw [add_mul,one_mul,show X*D=Y from fact]; simp [D,H,shift,add_assoc]
  have hd : 0<D.det.re ∧ D.det.im=0 := positive hm ht hg ot
  have hh : 0<H.det.re ∧ H.det.im=0 := positive hm hs hg ho
  have hh' := congrArg Matrix.det fac
  rw [det_mul] at hh'
  rw [←hh',Complex.mul_re,Complex.mul_im,hd.2,mul_zero,mul_zero,sub_zero,zero_add] at hh
  have pos := pos_of_mul_pos_left hh.1 hd.1.le
  have un : IsUnit (1+X) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (fun eq => by rw [eq,Complex.zero_re] at pos; exact lt_irrefl _ pos))
  refine ⟨pos,(mul_eq_zero.mp hh.2).resolve_right hd.1.ne',regularized_det_lower X un ?_ ?_⟩
  · have dt : IsUnit D ∧ ‖D⁻¹‖ ≤ m⁻¹ := gap hm ht
    have x : X = Y*D⁻¹ := by rw [←fact,Matrix.mul_assoc,Matrix.mul_nonsing_inv D
        ((isUnit_iff_isUnit_det _).mp dt.1),mul_one]
    have sq (Z : Mat) : squareSum Zᴴ = squareSum Z := by
      simp only [squareSum,conjTranspose_apply,Complex.star_def,RCLike.norm_conj]
      rw [Finset.sum_comm]
    rw [x,←sq,conjTranspose_mul]
    apply (square_product_le ..).trans
    rw [l2_opNorm_conjTranspose, sq]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) dt.2 2) b
      (by unfold squareSum; positivity) (sq_nonneg _)
  · have hu : IsUnit H ∧ ‖H⁻¹‖ ≤ m⁻¹ := gap hm hs
    have h := Matrix.mul_nonsing_inv H ((isUnit_iff_isUnit_det _).mp hu.1)
    have inv : (1+X)⁻¹ = 1-Y*H⁻¹ := by
      rw [inv_eq_right_inv (show (1+X)*(D*H⁻¹)=1 by rw [←Matrix.mul_assoc,fac,h])]
      have h' : D+Y=H := by simp [H,D,shift,add_assoc]
      exact eq_sub_of_add_eq (by rw [←add_mul,h',h])
    have oneBound : ‖(1:Mat)‖≤1 := by
      rw [cstar_norm_def,map_one]
      exact ContinuousLinearMap.norm_id_le
    rw [inv]
    exact (norm_sub_le ..).trans (add_le_add oneBound ((norm_mul_le ..).trans
      (mul_le_mul ((opnorm Y).trans (sqrt_le_sqrt b)) hu.2 (norm_nonneg _) (sqrt_nonneg _))))

end Chiral
end UV.RelativeSoft
