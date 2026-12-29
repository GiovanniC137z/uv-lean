import UV.OpticalEndpointFormSuperpose
import UV.OpticalEndpointFormBasis

/-! Joint matter and Maxwell occupation levels with arbitrary nonnegative photon dispersion. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [DecidableEq I] [LinearOrder K] [DecidableEq Γ]

def weighted (e:I→ℝ):FiniteVec I→ₗ[ℂ] Hilbert I:=
  Finsupp.linearCombination ℂ (fun i=>(e i:ℂ) • atom i)

theorem weighted_at (e:I→ℝ) (x:FiniteVec I) (i:I):
    weighted e x i=(e i:ℂ)*x i:=by
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add x y a b=>simp [a,b,mul_add]
  | single j c=>
    rw [weighted,Finsupp.linearCombination_single]
    by_cases k:i=j
    · subst j;simp [atom,mul_comm]
    simp [atom,Pi.single_eq_of_ne k,Finsupp.single_eq_of_ne k]

def level (e:I→ℝ) (x y:FiniteVec I):ℂ:=⟪embed I x,weighted e y⟫

theorem level_diag (e:I→ℝ) (x:FiniteVec I):
    (level e x x).re=∑ i∈x.support,e i*‖x i‖^2:=by
  rw [level,resolve,sum_inner,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left,basis_pair,weighted_at,mul_left_comm,Complex.conj_mul',
    ←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]

theorem level_pair (e:I→ℝ):Pairing (level e):=by
  refine ⟨fun x y=>?_,fun x y z=>?_,fun x y c=>?_⟩
  · unfold level
    rw [inner_conj_symm,lp.inner_eq_tsum,lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    simp only [RCLike.inner_apply,embed_at,weighted_at,map_mul,Complex.conj_ofReal]
    ring
  · simp only [level,map_add,inner_add_left]
  simp only [level,map_smul,inner_smul_left]

theorem regular_level {e:I→ℝ} (h:∀ i,0≤e i):
    Regular (embed I) (fun _=>level e):=by
  refine ⟨fun _=>level_pair e,fun _ _=>measurable_const,?_,?_⟩
  · intro y _ _ _
    refine ⟨‖weighted e y‖,norm_nonneg _,fun x _ _=>?_⟩
    rw [mul_comm]
    exact norm_inner_le_norm ..
  intro _ _ x
  rw [level_diag]
  exact Finset.sum_nonneg fun i _=>mul_nonneg (h i) (sq_nonneg _)

def free (m:ℝ) (ph:Γ→ℝ) (a:Label K Γ):ℝ:=m*a.1.card+ph a.2
def number (x:Test K Γ):ℝ:=∑ a∈x.support,(a.1.card:ℝ)*‖x a‖^2

omit [LinearOrder K] [DecidableEq Γ] in
theorem number_nonneg (x:Test K Γ):0≤number x:=Finset.sum_nonneg fun _ _=>by positivity
theorem number_le {ph:Γ→ℝ} (p:∀ z,0≤ph z) (m:ℝ) (x:Test K Γ):
    m*number x≤(level (free m ph) x x).re:=by
  rw [level_diag,number,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _=>?_
  rw [←mul_assoc,free]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (p _)) (sq_nonneg _)

end Band

end UV.WilsonForm
