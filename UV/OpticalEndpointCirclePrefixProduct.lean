import UV.OpticalEndpointCirclePrefixArea

/-! Uniform domination and convergence to the identity for the uncut lattice determinant, without a sign assumption on individual histories. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

variable (l : ℤ)

theorem prefix_bound (N : ℕ) :
    ∃ c : ℝ,0≤c ∧ ∀ q : M.History, M.inside q.1 → ∀ n : ℕ,
      ‖(M.shorter n).stock l N (M.prefixAt q n)‖≤exp (c*M.B q.1) := by
  obtain ⟨C,hC,b⟩:=M.finite_cost
  refine ⟨(N:ℝ)*C,by positivity,fun q h n=>?_⟩
  apply le_of_tendsto' ((M.shorter n).stock_limit l N _ (M.prefix_inside q h n)).norm
  intro s
  rw [listed,norm_pow,mul_assoc,exp_nat_mul]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_prod]
  apply le_trans _ (exp_le_exp.mpr (b q.1 h _ (M.shift_c l q) (M.shift_unit l q) s))
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) fun k _=>
    (M.kept_small l q n k).1.trans (exp_le_exp.mpr (M.load_le l q n k))

theorem prefix_defect (q : M.History) (h : M.inside q.1) (n : ℕ) :
    ‖(M.shorter n).stock l 1 (M.prefixAt q n)-1‖≤
      exp (exp (∑' k,M.loadAt l q n k)*(∑' k,M.loadAt l q n k))-1 := by
  have a := M.load_sum l q h n
  have y := (M.shorter n).stock_limit l 1 _ (M.prefix_inside q h n)
  apply le_of_tendsto' ((y.sub_const 1).norm)
  intro s
  rw [listed,pow_one]
  let f (k : Site) := (M.shorter n).kept l k (M.prefixAt q n)-1
  have e := Finset.norm_prod_one_add_sub_one_le s f
  simp only [f,add_sub_cancel] at e
  refine le_trans e (sub_le_sub ?_ le_rfl)
  apply exp_le_exp.mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (a.sum_le_tsum s (fun k _=>M.load_nn l q n k)) (exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _=>(M.kept_small l q n k).2.trans ?_
  apply mul_le_mul_of_nonneg_right _ (M.load_nn l q n k)
  exact exp_le_exp.mpr (a.le_tsum k (fun k _=>M.load_nn l q n k))

theorem prefix_one (q : M.History) (h : M.inside q.1) :
    Tendsto (fun n=>(M.shorter n).stock l 1 (M.prefixAt q n)) atTop (𝓝 1) := by
  have a:=M.load_vanish l q h
  have b:=(Real.continuous_exp.continuousAt.tendsto.comp ((Real.continuous_exp.continuousAt.tendsto.comp a).mul a)).sub_const 1
  rw [mul_zero,exp_zero,sub_self] at b
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
      (fun _=>norm_nonneg _) (M.prefix_defect l q h))

theorem prefix_stock (N : ℕ) (q : M.History) (h : M.inside q.1) :
    Tendsto (fun n=>(M.shorter n).stock l N (M.prefixAt q n)) atTop (𝓝 1) := by
  have a := (M.prefix_one l q h).pow N
  rw [one_pow] at a
  apply a.congr
  intro n
  simp only [stock,relative,if_pos (M.prefix_inside q h n),determinant,pow_one]

end Model

end UV.OpticalMoment
