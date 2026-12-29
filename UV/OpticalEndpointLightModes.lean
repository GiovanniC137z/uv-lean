import UV.OpticalEndpointFormGround
import Mathlib.Analysis.InnerProductSpace.ProdL2
import UV.ContinueRadialPhotonSpread

/-! A real transverse oscillator in the number representation. The remaining Hilbert space includes the radial position and every other photon. The embedding J carries their shifted form norm. The chosen phase of basis vector n is (−i)^n, giving a coordinate proportional to the difference of the ladder operators. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Ladder (X:Type) [NormedAddCommGroup X]:=lp (fun _:ℕ=>X) 2
structure Mode (V Z:Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] where
  k:ℝ
  pos:0<k
  J:V→L[ℂ]Z
  bound:∀ v,‖J v‖≤‖v‖
  inj:Function.Injective J
  total:DenseRange J
  comp:IsCompactOperator J
  field:Z→L[ℂ]Z

theorem squares (x:Ladder Z):HasSum (fun n=>‖x n‖^2) (‖x‖^2):=by
  simpa only [norm_sq_eq_re_inner (𝕜:=ℂ)] using
    Complex.reCLM.hasSum (lp.hasSum_inner (𝕜:=ℂ) x x)

omit [InnerProductSpace ℂ Z] in
theorem seq_of_sum (x:ℕ→Z) (h:Summable fun i=>‖x i‖^2):
    Memℓp x 2:=by
  apply (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).mpr
  simpa using h

omit [InnerProductSpace ℂ Z] in
theorem seq_eval (n:ℕ):Continuous fun x:Ladder Z=>x n:=
  (continuous_apply n).comp (lp.uniformContinuous_coe ..).continuous

def liftOp (A:Z→L[ℂ] H) : Ladder Z→ₗ[ℂ] Ladder H where
  toFun x:=⟨fun i=>A (x i),seq_of_sum _ (((squares x).summable.mul_left (‖A‖^2)).of_nonneg_of_le
    (fun _=>sq_nonneg _) fun i=>by rw [←mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _)⟩
  map_add' x y:=lp.ext <| funext fun i=>map_add A (x i) (y i)
  map_smul' c x:=lp.ext <| funext fun i=>map_smul A c (x i)

theorem image_at (A:Z→L[ℂ] H) (x:Ladder Z) (n:ℕ):liftOp A x n=A (x n):=rfl

theorem energy_le {x:Ladder Z} {y:Ladder H} (h:∀ n,‖x n‖≤‖y n‖):‖x‖≤‖y‖:=by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact hasSum_le (fun i=>pow_le_pow_left₀ (norm_nonneg _) (h i) _) (squares x) (squares y)

def amp (n:ℕ):ℝ:=√(n:ℝ)
theorem amp_sq (n:ℕ):amp n^2=(n:ℝ):=Real.sq_sqrt (Nat.cast_nonneg _)
theorem amp_nn (n:ℕ):0≤amp n:=sqrt_nonneg _

def inc (x:ℕ→Z) (n:ℕ):Z:=(amp n:ℂ) • x (n-1)
def dec (x:ℕ→Z) (n:ℕ):Z:=(amp (n+1):ℂ) • x (n+1)

theorem inc_zero (x:ℕ→Z):inc x 0=0:=by simp [inc,amp]
theorem amp_size (z:Z) (n:ℕ):‖(amp n:ℂ) • z‖^2=(n:ℝ)*‖z‖^2:=by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (amp_nn _),mul_pow,amp_sq]


end UV.RadialLight
