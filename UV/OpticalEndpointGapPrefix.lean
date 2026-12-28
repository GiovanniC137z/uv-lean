import UV.OpticalEndpointCirclePrefixProduct

/-! Prefix control with the full angular potential. The determinant and centrifugal integral have to be restricted to the same initial segment. -/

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

theorem same_strength (n:ℕ) : (M.shorter n).strength=M.strength := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem prefix_hold (q:M.History) (n:ℕ) :
    (M.shorter n).hold (M.prefixAt q n).1=exp (-(M.strength*M.clock q.1 (M.shorter n).T)) := by
  rw [hold,M.same_strength]
  congr 3
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (M.shorter n).ht.le]
  intro s hs
  have a:=congrArg Prod.fst (M.prefix_values q n hs)
  change (M.prefixAt q n).1.val s=q.1.val s at a
  simp only [a]

theorem prefix_gate (q:M.History) :
    Tendsto (fun n=>((M.shorter n).hold (M.prefixAt q n).1:ℂ)) atTop (𝓝 1) := by
  have b:Tendsto (fun n=>M.clock q.1 (M.shorter n).T) atTop (𝓝 0) := by
    rw [←M.clock_zero q.1]
    exact (M.clock_c q.1 _ (left_mem_Icc.mpr M.ht.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨M.to_origin, .of_forall fun n=>⟨(M.shorter n).ht.le,M.shorter_le n⟩⟩)
  have c:=Complex.continuous_ofReal.continuousAt.tendsto.comp (b.const_mul M.strength).neg.rexp
  simp only [mul_zero,neg_zero,exp_zero,Complex.ofReal_one] at c
  exact c.congr (fun n=>congrArg Complex.ofReal (M.prefix_hold q n).symm)

def prefixOccupation (p:M.Path) (n:ℕ) := ∫ t in (0:ℝ)..(M.shorter n).T,M.E.rate (p.val t)

theorem prefix_cost (l:ℤ) :
    ∃ L:ℝ,0≤L ∧ ∀ q:M.History,M.inside q.1→∀ n:ℕ,∀ s:Finset Site,
      (∑ k∈s,M.loadAt l q n k) ≤ L*M.prefixOccupation q.1 n := by
  obtain ⟨L,h,b⟩:=M.symbol_bound
  obtain ⟨C,c,z⟩:=M.trace_price
  refine ⟨L*C,mul_nonneg h c,?_⟩
  intro q hi n s
  have v (k:Site) (_:k∈s) : IntervalIntegrable (fun t=>‖M.driveAt l k q t‖)
      volume 0 (M.shorter n).T := (M.driveAt_c l k q).norm.intervalIntegrable _ _
  unfold loadAt Flow.area prefixOccupation
  rw [←intervalIntegral.integral_finset_sum v,←intervalIntegral.integral_const_mul]
  have i:IntervalIntegrable (fun t=>∑ k∈s,‖M.driveAt l k q t‖) volume 0 (M.shorter n).T := by
    rw [show (fun t=>∑ k∈s,‖M.driveAt l k q t‖)=∑ k∈s,fun t=>‖M.driveAt l k q t‖ by
      funext t;rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum s v
  have m:= (M.E.rate_c q.1).mono (Icc_subset_Icc le_rfl (M.shorter_le n))
  apply intervalIntegral.integral_mono_on (M.shorter n).ht.le i
    ((m.intervalIntegrable_of_Icc (M.shorter n).ht.le).const_mul _)
  intro t ht
  have r:=M.inside_point hi (t:=t) ⟨ht.1,ht.2.trans (M.shorter_le n)⟩
  obtain ⟨a,g⟩:=z _ r M.bias
  change (∑ k∈s,‖M.drive q.1 (M.momentum k+M.bias) (M.shift l q) t‖)≤_
  simp only [M.drive_norm q.1 _ (M.shift_unit l q)]
  refine (Finset.sum_le_sum (fun k _=>b _ r.1 (M.momentum k+M.bias))).trans ?_
  rw [←Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((a.sum_le_tsum s (fun _ _=>M.envelope_nn _ _)).trans g) h

theorem restricted_stock (l:ℤ) (N:ℕ) :
    ∃ c:ℝ,0≤c ∧ ∀ q:M.History,M.inside q.1→∀ n:ℕ,
      ‖(M.shorter n).stock l N (M.prefixAt q n)‖≤exp (c*M.prefixOccupation q.1 n) := by
  obtain ⟨C,hC,b⟩:=M.prefix_cost l
  refine ⟨(N:ℝ)*C,by positivity,fun q h n=>?_⟩
  apply le_of_tendsto' ((M.shorter n).stock_limit l N _ (M.prefix_inside q h n)).norm
  intro s
  rw [listed,norm_pow,mul_assoc,exp_nat_mul]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_prod]
  apply le_trans _ (exp_le_exp.mpr (b q h n s))
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) fun k _=>(M.kept_small l q n k).1

end Model

end UV.OpticalMoment
