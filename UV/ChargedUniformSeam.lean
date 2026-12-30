import UV.SpinGapConclusion

/-! Uniform retained scalar return over every |j| ≥ 1. All angular modes
are compared to the same Friedrichs operator with j = 1. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure weightedCollarMultiplier
  weighted_collar_multiplier_norm_sq collarHSSq)
open UV.FurtherBoundaryCollar (stretched_exponential_absorbs_power)
open UV.ExpandedTorusDeterminant (MomentumSpace torusWeight torusWeight_log_growth
  torusWeight_aestronglyMeasurable torusWeight_positive)
open scoped ContDiff Topology ENNReal
namespace UV.SpinGap

private theorem seam_rate {L k : ℝ} (hL : 0 ≤ L) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      L/t^4 * exp (-k*t^(-3/5:ℝ)) ≤
      C*t^(-1/2:ℝ) * exp (-(k/2)*t^(-3/5:ℝ)) := by
  obtain ⟨B,hB,hb⟩ := stretched_exponential_absorbs_power (T:=1) (a:=3/5)
    (by norm_num) (show 0 < k/2 by positivity) (7/2)
  refine ⟨L*B+1,by positivity,?_⟩
  intro t ht
  have htp := ht.1
  have ident : t^(-(7/2):ℝ)*t^(-1/2:ℝ) = (t^4)⁻¹ := by
    rw [← rpow_add htp,show -(7/2:ℝ)+ -1/2 = -((4:ℕ):ℝ) by norm_num,
      rpow_neg htp.le,rpow_natCast]
  have hbb : t^(-(7/2):ℝ) * exp (-(k/2)*t^(-3/5:ℝ)) ≤ B := by
    simpa only [show (-(3/5):ℝ) = -3/5 by norm_num] using hb t ht
  have he : exp (-k*t^(-3/5:ℝ)) = exp (-(k/2)*t^(-3/5:ℝ))^2 := by
    rw [sq,←exp_add]; congr 1; ring
  rw [div_eq_mul_inv,← ident,he]
  calc
    _ = L*(t^(-(7/2):ℝ)*exp (-(k/2)*t^(-3/5:ℝ))) * t^(-1/2:ℝ) *
        exp (-(k/2)*t^(-3/5:ℝ)) := by ring
    _ ≤ _ := by gcongr; exact (mul_le_mul_of_nonneg_left hbb hL).trans (by linarith)

def scalarPotential (j : ℝ) : Potential where
  V := potential j
  smooth := by
    unfold potential
    exact (contDiffOn_const.div (contDiffOn_id.pow _) (fun _ hr => pow_ne_zero _ hr.1.ne')).add
      (contDiffOn_const.div (contDiffOn_id.pow _) (fun _ hr => pow_ne_zero _ hr.1.ne'))
  pos := by
    intro r hr
    have := hr.1
    unfold potential
    positivity

/-- No mode-dependent constant or time window. The density is the actual
torus determinant and the squared Hilbert-Schmidt norm is a basis sum. -/
theorem charged_seam (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {κ : ℝ} (hκ : 0 < κ) (m N : ℝ) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
    ∀ j : ℝ, 1 ≤ |j| →
    (∃ H, FriedrichsHeat (potential j) H ∧
      ∀ K, FriedrichsHeat (potential j) K → ∀ t, 0 < t → K t = H t) ∧
    ∀ H, FriedrichsHeat (potential j) H →
    ∀ t ∈ Ioc (0:ℝ) 1, ∃ A : ModeOperator,
      (∀ x, ∀ᵐ r ∂radialMeasure,
        A x r = weightedCollarMultiplier (torusWeight B m κ N) t r * complexify (H t) x r) ∧
      ∀ {ι : Type} [Countable ι] (b : HilbertBasis ι ℝ RealRadialL2),
        collarHSSq (complexRadialBasis b) A ≤
          ENNReal.ofReal (C*t^(-1/2:ℝ) * exp (-k*t^(-3/5:ℝ))) := by
  classical
  have hc : 0 < (1:ℝ)/3 := by norm_num
  obtain ⟨ι,b,e,he⟩ := greenOperator_eigenbasis hc
  let F := torusWeight B m κ N
  have hF := torusWeight_aestronglyMeasurable B m N hκ
  have hF0 : ∀ r ∈ Ioc 0 1, 0 ≤ F r := fun _ hr => (torusWeight_positive B hκ hr.1).le
  obtain ⟨L,hL,hFb⟩ := torusWeight_log_growth (m:=m) B hκ N
  obtain ⟨P,k,hP,hk,hdiag⟩ := actual_retained_diagonal_bound hc hL b e he F hF0 hFb
  obtain ⟨C,hC,hrate⟩ := seam_rate hP hk
  refine ⟨C,k/2,hC,by positivity,fun j hj => ⟨?_,?_⟩⟩
  · obtain ⟨H,hH⟩ := (scalarPotential j).heat_exists
    exact ⟨H,hH,fun K hK _ ht => (scalarPotential j).heat_unique hK hH ht⟩
  intro H hH t ht
  have hm : ∀ r ∈ Ioo (0:ℝ) 1, potential (3*(1/3)) r ≤ potential j r := by
    intro r hr
    have hj' : 1 ≤ j^2 := by nlinarith [sq_abs j]
    unfold potential
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity))
  let D := spectralHeatDiagonal (1/3) b e (2*t)
  have hD : ∀ r, 0 ≤ D r := fun r => spectralHeatDiagonal_nonneg _ _ _ _ r
  have hvec := heat_vector_bound hc b e he ht.1 (scalarPotential j).smooth hm hH
  have hM : AEStronglyMeasurable (weightedCollarMultiplier F t) radialMeasure := by
    unfold weightedCollarMultiplier
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hF).mul
        (by fun_prop : Continuous (fun r : ℝ => Real.exp (-r^2/(2*t)))).aestronglyMeasurable)
  have hK : ∀ᵐ r ∂radialMeasure, ‖weightedCollarMultiplier F t r‖^2 * D r ≤
      C*t^(-1/2:ℝ) * exp (-(k/2)*t^(-3/5:ℝ)) := by
    filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with r hr
    rw [weighted_collar_multiplier_norm_sq (hF0 r hr)]
    exact (hdiag _ ht.1 r hr).trans (hrate t ht)
  letI := actual_green_index_countable hc b e he
  obtain ⟨A,hA,_⟩ := weighted_columns b (H t) D hD hvec _ hM hK
  refine ⟨A,hA,?_⟩
  intro α _ d
  obtain ⟨A',hA',_,ha⟩ := weighted_columns d (H t) D hD hvec _ hM hK
  have eq : A = A' := ContinuousLinearMap.ext fun x => Lp.ext (by
    filter_upwards [hA x,hA' x] with r hr hr' using hr.trans hr'.symm)
  rw [eq]
  exact ha

end UV.SpinGap
