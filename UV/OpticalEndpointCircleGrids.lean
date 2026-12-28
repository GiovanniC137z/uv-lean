import UV.OpticalEndpointCircleRestriction

/-! Match both continuous restrictions with a product of the two conditional path measures at every mesh level. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory UV.NeutralTipCharge
namespace RadialCut
attribute [local instance] lawProb
variable {T : ℝ}

abbrev double (hT : 0<T) := (branch hT ×ₖ branch hT) ∘ₘ law

def reg (T : ℝ) (n : ℕ) := Prod.map (forward T n) (forward T n)
theorem reg_m (T : ℝ) (n : ℕ) : Measurable (reg T n) := (forward_m T n).prodMap (forward_m T n)

theorem double_mesh (hT : 0<T) (n : ℕ) :
    (double hT).map (reg T n) = (neutralGridLaw (T/2^n) (2^n+2^n)).map (pieces (2^n) (2^n)) := by
  rw [fork (div_pos hT (by positivity : (0:ℝ)<2^n)),double,Measure.map_comp _ _ (reg_m T n),
    reg,←Kernel.map_prod_map _ _ (forward_m T n) (forward_m T n)]
  haveI := run_prob (div_pos hT (by positivity : (0:ℝ)<2^n)) (2^n)
  haveI := Kernel.IsMarkovKernel.map (branch hT) (forward_m T n)
  apply Measure.bind_congr_right
  filter_upwards [conditional_grid hT n] with r e
  simp only [Kernel.prod_apply,e]

theorem on_mesh (hT : 0<T) (n i : ℕ) : T*(min i (2^n):ℕ)/2^n∈Icc (0:ℝ) T := by
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left ?_ hT.le)⟩
  exact_mod_cast (min_le_right i (2^n))

theorem split_mesh (hT : 0<T) (n : ℕ) :
    ((neutralContinuousRadialLaw hT).map (pair hT)).map (reg (T/2) n)=
      (double (half_pos hT)).map (reg (T/2) n) := by
  let L (i : ℕ) : Fin (2^(n+1)+1) := ⟨2^n+(2^n-i),by
    have a := Nat.sub_le (2^n) i
    rw [pow_succ]
    omega⟩
  let R (i : ℕ) : Fin (2^(n+1)+1) := ⟨min i (2^n),by
    have a := min_le_right i (2^n)
    have z := Nat.zero_le (2^n)
    rw [pow_succ]
    omega⟩
  let f (p : Fin (2^(n+1)+1)→ℝ) := (p ∘ L,p ∘ R)
  have mf : Measurable f := (measurable_pi_lambda _ fun _=>measurable_pi_apply _).prodMk
    (measurable_pi_lambda _ fun _=>measurable_pi_apply _)
  have e := congrArg (fun μ=>Measure.map f μ) (neutral_continuous_radial_grid hT (n+1))
  dsimp only at e
  rw [Measure.map_map mf (measurable_pi_lambda _ fun _=>observe _),
    Measure.map_map mf (measurable_pi_lambda _ fun _=>measurable_pi_apply _)] at e
  rw [Measure.map_map (reg_m _ _) (pair_m hT),double_mesh]
  change _=(neutralGridLaw (T/2/2^n) (2^n+2^n)).map _
  have g : neutralGridLaw (T/2/2^n) (2^n+2^n)=neutralDyadicGrid T (n+1) := by
    unfold neutralDyadicGrid
    rw [pow_succ,pow_succ,Nat.mul_two]
    congr 1
    ring
  rw [g]
  refine Eq.trans ?_ e
  apply congrArg (Measure.map · (neutralContinuousRadialLaw hT))
  funext p
  apply Prod.ext
  · funext i
    change (portion hT false p).val (T/2*(min i (2^n):ℕ)/2^n)=
      p.val (T-T*((2^n+(2^n-i):ℕ):ℝ)/2^(n+1))
    rw [portion_at hT _ p (on_mesh (half_pos hT) n i),if_neg Bool.false_ne_true]
    congr 1
    rw [show 2^n-i=2^n-min i (2^n) by omega,Nat.cast_add,Nat.cast_sub (min_le_right _ _),
      Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    field_simp
    ring
  · funext i
    change (portion hT true p).val (T/2*(min i (2^n):ℕ)/2^n)=
      p.val (T-T*(min i (2^n):ℕ)/2^(n+1))
    rw [portion_at hT _ p (on_mesh (half_pos hT) n i),if_pos rfl]
    congr 1
    rw [pow_succ]
    field_simp

end RadialCut

end UV.OpticalMoment
