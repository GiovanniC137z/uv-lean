import Mathlib.Analysis.InnerProductSpace.Adjoint
import UV.NextElasticOptical
import UV.PhotonReservoirTransfer

noncomputable section
namespace UV.PhotonReservoir
open Real MeasureTheory Set
open scoped RealInnerProductSpace
open private orbit from UV.NextElasticOptical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem rotate_source (J : H →L[ℝ] H) (a u w : H)
    (ha : J a = 0) (hu : J u = w) (hw : J w = -u) (θ k : ℝ) :
    NormedSpace.exp ℝ (θ • J) (a + k • u) =
      a + k • (cos θ • u + sin θ • w) := by
  let x := fun t : ℝ => a + k • (cos (t*θ) • u + sin (t*θ) • w)
  have h (t : ℝ) : HasDerivAt x ((θ • J) (x t)) t := by
    have d := (hasDerivAt_id' t).mul_const θ
    apply ((((d.cos.smul_const u).add (d.sin.smul_const w)).const_smul k).const_add a).congr_deriv
    simp only [x,ContinuousLinearMap.smul_apply,map_add,map_smul,ha,hu,hw]
    module
  simpa [x] using orbit (θ • J) x h

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

omit [CompleteSpace H] in
theorem neutral_row (D : PairData μ) (n b : H) (R : H →L[ℝ] H) (X : ℝ)
    (hn : ‖n‖=1) (hb : ‖b‖=1) (ho : ⟪n,b⟫=0)
    (rn : R n = X⁻¹ • n) (rb : R b = (X+node μ)⁻¹ • b) :
    let y := √(light μ) • n + √(heavy μ) • b
    ‖y‖^2 = mass μ ∧ ⟪y,R y⟫ = neutral μ X := by
  obtain ⟨_,hp,hl,_⟩ := unique_reservoir D
  have hob : ⟪b,n⟫ = 0 := by rw [real_inner_comm,ho]
  intro y
  rw [←real_inner_self_eq_norm_sq]
  simp only [y,map_add,map_smul,rn,rb,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,ho,hob,real_inner_self_eq_norm_sq,hn,hb,one_pow,mul_one,mul_zero,add_zero,zero_add]
  constructor
  · simp only [norm_smul,Real.norm_eq_abs,hn,hb,mul_one,sq_abs,sq_sqrt hl,sq_sqrt hp.le]
    unfold light
    ring
  · unfold neutral
    rw [←mul_assoc,←mul_assoc, mul_comm (√(light μ)) X⁻¹,mul_assoc,←pow_two,sq_sqrt hl,
      mul_comm (√(heavy μ)) (X+node μ)⁻¹,mul_assoc _ (√(heavy μ)),←pow_two,sq_sqrt hp.le]
    ring

/-- Work on the realification of one transverse polarization. R and E are
the free resolvent and charged spectral projection. The output is evaluated
in the rotated basis, using isometry for the return from the charged sector. -/
theorem rotated_channels (D : PairData μ) (θ X : ℝ) (a u w : H)
    (J R E : H →L[ℝ] H) (I : Set ℝ)
    (generator : ∀ x, J x = ⟪u,x⟫ • w - ⟪w,x⟫ • u)
    (wu : ⟪u,w⟫=0) (hw : ‖w‖=1)
    (unit : ‖a‖=1) (au : ⟪a,u⟫=0) (aw : ⟪a,w⟫=0)
    (ra : R a = X⁻¹ • a) (sym : ∀ x y, ⟪x,R y⟫=⟪R x,y⟫)
    (uw : ⟪u,R w⟫=0)
    (n b : H) (hn : ‖n‖=1) (hb : ‖b‖=1) (ho : ⟪n,b⟫=0)
    (rn : R n = X⁻¹ • n) (rb : R b = (X+node μ)⁻¹ • b)
    (row : √(mass μ) • u = √(light μ) • n + √(heavy μ) • b)
    (rw' : ⟪w,R w⟫ = continuum μ X / mass μ)
    (ea : E a=0) (eu : E u=0) (ew : ‖E w‖^2 = μ.real I / mass μ)
    :
    let U := NormedSpace.exp ℝ (θ • J)
    let source := a + √(mass μ) • u
    ⟪source,star U (R (U source))⟫ = photon μ (sin θ^2) X ∧
      ‖star U (E (U source))‖^2 = sin θ^2 * μ.real I := by
  obtain ⟨_,hp,hl,_⟩ := unique_reservoir D
  have ru : ⟪√(mass μ) • u,R (√(mass μ) • u)⟫ = neutral μ X := by
    rw [row]
    exact (neutral_row D n b R X hn hb ho rn rb).2
  unfold light at hl
  have hm : 0<mass μ := by linarith
  have hu := (neutral_row D n b R X hn hb ho rn rb).1
  rw [←row,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt hm.le] at hu
  have uu : ‖u‖^2=1 := mul_left_cancel₀ hm.ne' (hu.trans (mul_one _).symm)
  have ja : J a=0 := by rw [generator,real_inner_comm a u,real_inner_comm a w,au,aw];simp
  have ju : J u=w := by rw [generator,real_inner_comm u w,wu,real_inner_self_eq_norm_sq,uu];simp
  have jw : J w= -u := by rw [generator,wu,real_inner_self_eq_norm_sq,hw];simp
  have ar (x : H) (hx : ⟪a,x⟫=0) : ⟪a,R x⟫=0 := by rw [sym,ra,real_inner_smul_left,hx,mul_zero]
  have rev (x y : H) (hx : ⟪x,R y⟫=0) : ⟪y,R x⟫=0 := by rw [real_inner_comm,←sym,hx]
  have aa : ⟪a,R a⟫=X⁻¹ := by rw [ra,real_inner_smul_right,real_inner_self_eq_norm_sq,unit];ring
  have skew : θ • J ∈ skewAdjoint (H →L[ℝ] H) := by
    rw [skewAdjoint.mem_iff,ContinuousLinearMap.star_eq_adjoint]
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,generator,generator,
      inner_neg_left,real_inner_smul_right,real_inner_smul_left,inner_sub_right,
      inner_sub_left,real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_comm w x,real_inner_comm u x]
    ring
  have back (v : H) : ‖star (NormedSpace.exp ℝ (θ • J)) v‖^2 = ‖v‖^2 := by
    have h := (unitary.mem_iff.mp (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ℝ skew)).2
    have ret := DFunLike.congr_fun h v
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.one_apply] at ret
    rw [←real_inner_self_eq_norm_sq,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.star_eq_adjoint,ret,
      real_inner_self_eq_norm_sq]
  dsimp only
  rw [back,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,rotate_source J a u w ja ju jw]
  constructor
  · rw [map_add,map_smul,map_add,map_smul,map_smul]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      ar u au,ar w aw,rev _ _ (ar u au),rev _ _ (ar w aw),uw,rev _ _ uw,aa,rw',
      mul_zero,zero_add,add_zero]
    rw [photon,←ru,map_smul,real_inner_smul_left,real_inner_smul_right]
    have tr : 1-sin θ^2=cos θ^2 := by linarith [sin_sq_add_cos_sq θ]
    rw [tr]
    field_simp
    ring_nf
    rw [sq_sqrt hm.le]
  · rw [map_add,map_smul,map_add,map_smul,map_smul,ea,eu,smul_zero,
      zero_add,zero_add,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,sq_sqrt hm.le,ew]
    field_simp
end UV.PhotonReservoir
