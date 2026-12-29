import UV.LocalNormalSlot

/-! The Schur estimate on every finite region. The symmetric average uses only the absolute equal-time covariance and its whole-space integral. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {W:Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
namespace Frame
variable {F:NormalField} (A:Frame F W) (D:Region)
variable (v:W)
variable [CompleteSpace W]

def vec:W:=∫ x,A.U v x ∂D.μ
def double (p:S × S):ℂ:=⟪A.U v p.1,A.U v p.2⟫

omit [CompleteSpace W] in
theorem amgm (p:S × S):
    ‖A.double v p‖≤(A.row v p+A.row v p.swap)/2:=by
  change ‖⟪A.U v p.1,A.U v p.2⟫‖≤(‖A.f v p.1‖^2*A.corr p.1 p.2+
    ‖A.f v p.2‖^2*A.corr p.2 p.1)/2
  rw [U,U,inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj,
    A.symm p.2]
  change ‖A.f v p.1‖*(‖A.f v p.2‖*A.corr p.1 p.2)≤_
  nlinarith only [mul_nonneg (sq_nonneg (‖A.f v p.1‖-‖A.f v p.2‖)) (A.nn p.1 p.2)]

theorem schur:‖A.vec D v‖^2≤A.costSlot D v*cost F:=by
  have h:=A.row_i D v
  have i:Integrable (fun p=> (A.row v p+A.row v p.swap)/2) (D.μ.prod D.μ):=
    (h.add h.swap).div_const _
  have k:Integrable (A.double v) (D.μ.prod D.μ):=by
    apply i.mono' _ (ae_of_all _ (A.amgm v))
    have t:Continuous (A.U v):=(A.f_cont v).smul A.cont
    exact ((t.comp continuous_fst).inner (t.comp continuous_snd)).aestronglyMeasurable
  have m:=norm_integral_le_of_norm_le (f:=A.double v) i (ae_of_all _ (A.amgm v))
  have hs:Integrable (fun p=>A.row v p.swap) (D.μ.prod D.μ):=h.swap
  rw [integral_div,integral_add h hs,integral_prod_swap,add_self_div_two] at m
  have e:(∫ p,A.double v p ∂D.μ.prod D.μ)=⟪A.vec D v,A.vec D v⟫:=by
    rw [integral_prod _ k]
    simp only [double,integral_inner (A.U_i D v)]
    rw [vec]
    conv_lhs =>
      arg 2;ext x
      rw [←inner_conj_symm]
    rw [integral_conj,integral_inner (A.U_i D v),inner_conj_symm]
  rw [e] at m
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact (Complex.re_le_norm _).trans (m.trans (A.row_le D v))

end Frame
end UV.LocalNormal
