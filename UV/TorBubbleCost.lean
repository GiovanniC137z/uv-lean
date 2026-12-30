import UV.TorBubbleContract

/-! Absolute graph cost after one depth average, with all the internal
transverse polarizations contracted at the routed momenta. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
namespace UV.SoftMass.Torus
open EuclideanLattice

def exchangeWeight (Q : DiracMomentum) (n : ℕ) := (‖Q‖^(2*(n-1)))⁻¹
def graphCost (μ : Measure ℝ) (m e : ℝ) (Q : DiracMomentum) (i : Polar Q) (n : ℕ) :=
  ENNReal.ofReal (exchangeWeight Q n) *
  ∑' ks : Fin n → Index 4, ENNReal.ofReal |∫ L,contract L m e Q i i n ks ∂μ|

def routeCost (m e : ℝ) (Q : DiracMomentum) (i : Polar Q) (n : ℕ) (L : ℝ) :=
  ∑' ks : Fin n → Index 4, ENNReal.ofReal |contract L m e Q i i n ks|

theorem route_continuous (m e : ℝ) (Q : DiracMomentum) (i : Polar Q) (n : ℕ)
    (ks : Fin n → Index 4) : Continuous (fun L => contract L m e Q i i n ks) := by
  have h : (fun L => contract L m e Q i i n ks) =
      fun L => contract 0 m e Q i i n ks * exp (-L*∑ a, rate Q (ks a)) :=
    funext fun L => contract_rate L m e Q i i n ks
  rw [h]
  exact continuous_const.mul (by fun_prop)

theorem route_meas (m e : ℝ) (Q : DiracMomentum) (i : Polar Q) (n : ℕ) :
    Measurable (routeCost m e Q i n) :=
  Measurable.ennreal_tsum fun ks => (route_continuous m e Q i n ks).measurable.abs.ennreal_ofReal

theorem signed_average {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ L ∂μ, 0≤L)
    (m e : ℝ) (Q : DiracMomentum) (i : Polar Q) (n : ℕ) (ks : Fin n → Index 4) :
    ENNReal.ofReal |∫ L, contract L m e Q i i n ks ∂μ| =
      ∫⁻ L, ENNReal.ofReal |contract L m e Q i i n ks| ∂μ := by
  let f := fun L : ℝ => exp (-L*∑ j, rate Q (ks j))
  have hf : Integrable f μ := by
    refine (integrable_const (μ:=μ) (1:ℝ)).mono' (by unfold f;fun_prop) ?_
    filter_upwards [hμ] with L hL
    rw [Real.norm_of_nonneg (show 0 ≤ f L from (exp_pos _).le)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL)
      (Finset.sum_nonneg fun _ _ => by unfold rate;positivity))
  have he : (fun L => contract L m e Q i i n ks) =
      fun L => contract 0 m e Q i i n ks * f L :=
    funext fun L => contract_rate L m e Q i i n ks
  have eq (L : ℝ) : contract L m e Q i i n ks = contract 0 m e Q i i n ks*f L := congrFun he L
  conv_lhs => rw [he]
  conv_rhs => arg 2;ext L;rw [eq]
  rw [integral_const_mul,abs_mul,abs_of_nonneg (integral_nonneg
      (show ∀ L, 0 ≤ f L from fun L => (exp_pos _).le)),←integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hf.const_mul _)
      (.of_forall fun L => mul_nonneg (abs_nonneg _) (exp_pos _).le)]
  simp only [abs_mul,show ∀ L, |f L| = f L from fun L => abs_of_pos (exp_pos _)]

theorem graph_cost_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ L ∂μ, 0≤L)
    (m e : ℝ) (Q : DiracMomentum) (i : Polar Q) (n : ℕ) :
    graphCost μ m e Q i n =
      ENNReal.ofReal (exchangeWeight Q n) * ∫⁻ L,routeCost m e Q i n L ∂μ := by
  unfold graphCost routeCost
  rw [lintegral_tsum (fun ks =>
    (route_continuous m e Q i n ks).measurable.abs.ennreal_ofReal.aemeasurable)]
  simp_rw [signed_average hμ]

theorem route_bound {m L : ℝ} (hm : 0<m) (hL : 0<L)
    (e : ℝ) (Q : DiracMomentum) (i : Polar Q) (n : ℕ) :
    ENNReal.ofReal (|bubble L m e i Q|^n) ≤ routeCost m e Q i n L := by
  have h := contract_sum hm hL e Q i i n
  rw [if_pos rfl] at h
  rw [←abs_pow,←h.tsum_eq,routeCost]
  simp_rw [←Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm h.summable.norm)).trans_eq
    (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) h.summable.norm)

theorem graph_lower_bound {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ L ∂μ, 0≤L)
    {m : ℝ} (hm : 0<m) (e : ℝ) (Q : DiracMomentum) (i : Polar Q) (n : ℕ) :
    ENNReal.ofReal (exchangeWeight Q n) *
      (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (|bubble L m e i Q|^n) ∂μ) ≤
    graphCost μ m e Q i n := by
  rw [graph_cost_eq hμ]
  refine mul_le_mul_left' ((lintegral_mono_ae ?_).trans
    (setLIntegral_le_lintegral _ _)) _
  filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with L hL
  exact route_bound hm hL.1 e Q i n

end UV.SoftMass.Torus
