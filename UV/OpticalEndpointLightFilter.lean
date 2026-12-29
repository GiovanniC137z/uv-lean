import UV.OpticalEndpointLightFrame

/-! Bounded real spectral multipliers, including the Euclidean heat and the full ground projection. The auxiliary absolute value in the transfer time implements the even extension. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Transfer
variable {I Z:Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  (b:HilbertBasis I ℂ Z) (v:Z)

def coeff (i:I):=‖⟪v,b i⟫‖^2
theorem parseval:HasSum (coeff b v) (‖v‖^2):=by
  have s:=Complex.reCLM.hasSum (b.hasSum_inner_mul_inner v v)
  rw [Complex.reCLM_apply,←RCLike.re_eq_complex_re,←norm_sq_eq_re_inner] at s
  refine s.congr_fun fun i=>?_
  rw [Complex.reCLM_apply,←inner_conj_symm (b i) v,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_re];rfl

def apply (f:I→ℝ) (p:∀ i,f i∈Icc (0:ℝ) 1):Z:=by
  refine b.repr.symm ⟨fun i=>(f i:ℂ)*⟪b i,v⟫,?_⟩
  apply (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).mpr
  have h:Summable (fun i=>‖(f i:ℂ)*⟪b i,v⟫‖^2):=by
    apply (parseval b v).summable.of_nonneg_of_le (fun _=>sq_nonneg _)
    intro i
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (p i).1,norm_inner_symm,coeff]
    exact pow_le_pow_left₀ (mul_nonneg (p i).1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (p i).2) _
  simpa using h

theorem apply_at (f:I→ℝ) (p:∀ i,f i∈Icc (0:ℝ) 1) (i:I):
    ⟪b i,apply b v f p⟫=(f i:ℂ)*⟪b i,v⟫:=by
  rw [←b.repr_apply_apply,apply,LinearIsometryEquiv.apply_symm_apply]

def damping (t r:ℝ):=exp (-|t| *max 0 r)
def project (r:ℝ):ℝ:=if r=0 then 1 else 0
theorem cost (t r:ℝ):damping t r∈Icc (0:ℝ) 1:=
  ⟨exp_nonneg _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (le_max_left ..))⟩
theorem scale (r:ℝ):project r∈Icc (0:ℝ) 1:=by unfold project;split <;> simp
def flow (d:I→ℝ) (t:ℝ):Z:=apply b v (fun i=>damping t (d i)) (fun _=>cost ..)
def bottom (d:I→ℝ):Z:=apply b v (fun i=>project (d i)) (fun _=>scale _)
theorem flow_at (d:I→ℝ) (t:ℝ) (i:I):
    ⟪b i,flow b v d t⟫=(damping t (d i):ℂ)*⟪b i,v⟫:=apply_at ..
theorem bottom_at (d:I→ℝ) (i:I):
    ⟪b i,bottom b v d⟫=(project (d i):ℂ)*⟪b i,v⟫:=apply_at ..

end Transfer

end UV.RadialLight
