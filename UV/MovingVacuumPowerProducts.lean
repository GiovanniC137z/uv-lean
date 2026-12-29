import UV.MovingVacuumPowerMoments

/-! The ordered determinant at each finite spatial section, its absolute product limit, and the actual slab determinant obey a common bound with exponent 5/2. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.MovingVacuum

set_option maxHeartbeats 1300000

open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge
open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth UV.SeamResummed
open Model Hopping Product
variable (M:Model false)

variable {I:Type} [DecidableEq I] [Countable I] (b:M.CarrierBasis I) (N:ℕ)

def sectionValue (p:M.Path) (φ:ℝ→ℂ) (s:Finset Site):ℂ:=
  (∏ k∈s,M.factor p φ k)^N

theorem joint :
    ∃ A:ℝ,0<A ∧ ∀ p:M.Path,M.inside p→
      (∀ F:Flux,∀ e:ℝ,0<M.movingDet b p F e ∧ ‖M.movingDet b p F e‖≤exp (A*cost M p)) ∧
      ∀ φ:ℝ→ℂ,Continuous φ→(∀ t,‖φ t‖=1)→
        (∀ s,‖sectionValue M N p φ s‖≤exp (A*cost M p)) ∧
        Summable (fun k=>‖M.factor p φ k-1‖) ∧
        Tendsto (sectionValue M N p φ) atTop (𝓝 (M.determinant N p φ)) ∧
        1≤‖M.determinant N p φ‖ ∧ ‖M.determinant N p φ‖≤exp (A*cost M p):=by
  obtain ⟨C,h,f⟩:=M.absolute_product
  obtain ⟨D,q,l⟩:=M.complete_envelope b
  let A:ℝ:=1+N*C+D
  have pos:0<A:=by unfold A;positivity
  refine ⟨A*4,by positivity,fun p hp=>?_⟩
  have budget {v:ℝ} (g:v≤A):v*M.B p≤A*4*cost M p:=by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right g (M.B_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (integral_rate M p hp) pos.le)
  constructor
  · intro F e
    exact ⟨M.movingDet_pos b _ _ _,(l p hp F e).trans (exp_le_exp.mpr
      (budget (le_add_of_nonneg_left (by positivity))))⟩
  intro φ v t
  obtain ⟨s,k,u⟩:=f p hp φ v t
  have z:Tendsto (sectionValue M N p φ) atTop (𝓝 (M.determinant N p φ)):=k.hasProd.pow N
  have g:∀ y,‖sectionValue M N p φ y‖≤exp (A*4*cost M p):=by
    intro y
    rw [sectionValue,norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (u y).2 N).trans ?_
    rw [←Real.exp_nat_mul,←mul_assoc]
    exact exp_le_exp.mpr (budget (by unfold A;linarith))
  exact ⟨g,s,z,ge_of_tendsto z.norm (.of_forall fun y=>by
    rw [sectionValue,norm_pow];exact one_le_pow₀ (u y).1),le_of_tendsto z.norm (.of_forall g)⟩


end UV.OpticalMoment.MovingVacuum
