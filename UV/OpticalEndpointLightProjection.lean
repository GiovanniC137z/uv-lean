import UV.OpticalEndpointLightLimit

/-! The spectral projection of any vector is represented by a genuine form eigenvector. Testing against the complete system identifies it even for an unbounded Hamiltonian. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Resolution
open UV.WilsonForm UV.WilsonForm.Lowest ContinuousLinearMap
variable {V Z:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace V]
open Transfer
variable [CompleteSpace Z] {J:V→L[ℂ]Z} (B:Frame J) (μ:ℝ)

namespace Frame
def delta (i:B.I):=B.E i-μ
def proj (v:Z):=Transfer.bottom B.b v (B.delta μ)
omit [CompleteSpace V] [CompleteSpace Z] in
theorem lower (f:Floor J μ) (i:B.I):0≤B.delta μ i:=by
  have a:=congrArg Complex.re (B.level i (B.w i))
  have w:=f.2 (B.w i)
  rw [B.value,B.b.orthonormal.1,one_pow,mul_one] at w
  rw [B.value,Complex.re_ofReal_mul,←RCLike.re_eq_complex_re,←norm_sq_eq_re_inner,
    ←norm_sq_eq_re_inner,B.b.orthonormal.1,one_pow,mul_one] at a
  exact sub_nonneg.mpr (w.trans_eq a)

omit [CompleteSpace V] [CompleteSpace Z] in
theorem orth {w:V} (h:Level J μ w) (i:B.I) (g:B.delta μ i≠0):⟪B.b i,J w⟫=0:=by
  have a:=congrArg (conj:ℂ→ℂ) (B.level i w)
  rw [map_mul,inner_conj_symm,inner_conj_symm,Complex.conj_ofReal,h] at a
  have z:((B.E i:ℂ)-μ)*⟪B.b i,J w⟫=0:=by
    rw [sub_mul,←B.value,←a,sub_self]
  rw [←Complex.ofReal_sub] at z
  exact (mul_eq_zero.mp z).resolve_left (Complex.ofReal_ne_zero.mpr g)

omit [CompleteSpace V] [CompleteSpace Z] in
theorem fixed_pair {w:V} (h:Level J μ w) (v:Z):⟪J w,B.proj μ v⟫=⟪J w,v⟫:=by
  rw [←B.b.tsum_inner_mul_inner,←B.b.tsum_inner_mul_inner (J w) v]
  refine tsum_congr fun i=>?_
  rw [proj,bottom_at,project]
  split
  · rw [Complex.ofReal_one,one_mul]
  rename_i t
  rw [inner_eq_zero_symm.mp (B.orth μ h i t),zero_mul,zero_mul]

theorem projected (v:Z):∃ y:V,J y=B.proj μ v ∧ Level J μ y:=by
  let z:=B.proj μ v
  let y:V:=adjoint J ((μ:ℂ) • z)
  have h (x:V):⟪x,y⟫=(μ:ℂ)*⟪J x,z⟫:=by unfold y;rw [adjoint_inner_right,inner_smul_right]
  have d:J y=z:=by
    apply B.b.repr.injective
    refine lp.ext <| funext fun i=>?_
    rw [B.b.repr_apply_apply,B.b.repr_apply_apply]
    have a:=congrArg (conj:ℂ→ℂ) (B.level i y)
    rw [map_mul,inner_conj_symm,inner_conj_symm,Complex.conj_ofReal,h,B.value] at a
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (B.pos i)).ne')
    rw [←a]
    by_cases t:B.delta μ i=0
    · rw [show B.E i=μ from sub_eq_zero.mp t]
    have r:⟪B.b i,z⟫=0:=by
      unfold z proj
      rw [bottom_at,project,if_neg t,Complex.ofReal_zero,zero_mul]
    rw [r,mul_zero,mul_zero]
  exact ⟨y,d,fun x=>by rw [h,d]⟩

end Frame

end Resolution

end UV.RadialLight
