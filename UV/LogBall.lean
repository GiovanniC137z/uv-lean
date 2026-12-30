import UV.ShapeSampling

/-! Exact reciprocal count by the volume of sampled cells, for arbitrary shape, with both boundary inclusions. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



def window (R : ℝ) (x : V) := if ‖x‖≤R then (1:ℝ) else 0
theorem window_support (R : ℝ) :
    window R = (Metric.closedBall (0:V) R).indicator (fun _ => (1:ℝ)) := by
  funext x
  simp [window,Set.indicator,Metric.mem_closedBall]

theorem window_integrable (R : ℝ) : Integrable (window R) := by
  rw [window_support]
  exact (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
    Metric.isClosed_closedBall.measurableSet

theorem window_integral (hR : 0≤R) : (∫ x,window R x) = R^4*(π^2/2) := by
  rw [window_support,integral_indicator Metric.isClosed_closedBall.measurableSet,setIntegral_const,
    Measure.addHaar_real_closedBall volume _ hR,finrank_euclideanSpace,Fintype.card_fin,
    fourDimensional_unitBall_volume,smul_eq_mul,mul_one]

theorem finite_window (b : NormalReciprocalBasis) (R : ℝ) :
    {k : NormalReciprocalLattice b | ‖(k:V)‖≤R}.Finite := by
  have hc : IsClosed (NormalReciprocalLattice b : Set V) := by
    change IsClosed ((NormalReciprocalLattice b).toAddSubgroup : Set V)
    exact AddSubgroup.isClosed_of_discrete
  have h := tendsto_cofinite_cocompact_iff.mp (hc.tendsto_coe_cofinite_of_discreteTopology
    (inferInstanceAs (DiscreteTopology (NormalReciprocalLattice b)))) _ (isCompact_closedBall (0:V) R)
  simpa [Metric.closedBall,dist_zero_right] using h

def count (b : NormalReciprocalBasis) (R : ℝ) : ℝ :=
  ((finite_window b R).toFinset.card : ℝ)

theorem count_eq (b : NormalReciprocalBasis) (R : ℝ) :
    count b R = ∑' k : NormalReciprocalLattice b, window R k := by
  have he (k : NormalReciprocalLattice b) :
      k ∈ (finite_window b R).toFinset ↔ ‖(k:V)‖≤R := by simp
  unfold window
  rw [tsum_eq_sum (s:=(finite_window b R).toFinset)
    (fun k hk => if_neg (mt (he _).mpr hk))]
  rw [Finset.sum_congr rfl (g:=fun _ => (1:ℝ))
    (fun k hk => if_pos ((he k).mp hk))]
  simp [count]

theorem cells (b : NormalReciprocalBasis) :
    ∃ B : ℝ, 0≤B ∧ ∀ R : ℝ, 0≤R →
      cellVolume b*count b R ≤ (R+B)^4*(π^2/2) ∧
      (B≤R → (R-B)^4*(π^2/2) ≤ cellVolume b*count b R) := by
  obtain ⟨B,hB,h⟩ := sample_displacement b
  refine ⟨B,hB,fun R hR => ?_⟩
  have hdist (x : V) : |‖sample b 1 x‖-‖x‖| ≤ B := by
    simpa using (abs_norm_sub_norm_le (sample b 1 x) x).trans (h 1 zero_lt_one x)
  have hub (x : V) : ‖window R (sample b 1 x)‖ ≤ window (R+B) x := by
    unfold window
    split_ifs with ha hb hc
    · simp
    · linarith [(abs_le.mp (hdist x)).1]
    · norm_num
    · simp
  have hi := (window_integrable (R+B)).mono'
    (show AEStronglyMeasurable (fun x => window R (sample b 1 x)) volume from by
      rw [window_support]
      exact ((measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp
        (sample_measurable b 1)).aestronglyMeasurable) (Eventually.of_forall hub)
  have he := cell_integral b zero_lt_one (window R) hi
  simp only [one_smul,one_pow,one_mul,←count_eq] at he
  rw [show cellVolume b*count b R = _ from he.symm]
  have hu := integral_mono hi (window_integrable (R+B)) (fun x => (le_abs_self _).trans
    (show |window R (sample b 1 x)| ≤ window (R+B) x from by simpa using hub x))
  rw [window_integral (add_nonneg hR hB)] at hu
  refine ⟨hu,fun hl => ?_⟩
  rw [←window_integral (sub_nonneg.mpr hl)]
  apply integral_mono (window_integrable _) hi
  intro x
  change window (R-B) x ≤ window R (sample b 1 x)
  unfold window
  split_ifs <;> linarith [(abs_le.mp (hdist x)).2]

end UV.LogProfile
