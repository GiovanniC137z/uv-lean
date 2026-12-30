import UV.RestShellWardVertex

/-! The complete polarization term with arbitrary momentum in a pair of perpendicular unit directions. -/
noncomputable section
namespace UV.RestShell
open UV.SectorPlane UV.HeatMaxwell
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

theorem component (L m q : ℝ) (P : Euclidean) (u v : UnitVector Euclidean)
    (h : ⟪u.val,v.val⟫=0) :
    let Q := q • v.val
    let Z := symbolScalar m P Q
    vertex L m P Q u.val = squaredMark L Z • slash u.val -
      (((q*⟪P,Q⟫/m^2:ℝ):ℂ)*wardQuotient L Z*(⟪u.val,P⟫:ℂ)) • slash v.val := by
  intro Q Z
  have hs : slash Q=(q:ℂ) • slash v.val := by rw [slash,slash,show Q=q • v.val from rfl,map_smul,diracSlash_real_smul]
  have hv : ⟪u.val,symbolVector m P Q⟫=⟪P,Q⟫/m^2 * ⟪u.val,P⟫ := by
    simp only [symbolVector,Q,inner_add_right,real_inner_smul_right,h,mul_zero,zero_add]
  simp only [vertex,hs,hv,smul_sub,smul_smul]
  rw [mul_comm (wardQuotient L _) ((symbolScalar m P Q):ℂ),(wardQuotient_spec L _).2]
  dsimp only [Z]
  push_cast
  module

end UV.RestShell
