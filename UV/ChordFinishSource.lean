import UV.ChordFinishEmbed

/-! Absolute convergence and termwise charge differentiation for the
paired ordinary trace and Hilbert-Schmidt matrix. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open UV.SectorPlane.WilsonKernel
open scoped ComplexConjugate Matrix.Norms.L2Operator ContDiff Topology
local notation "V" => OSFourSpace
variable {d m : ℝ}

open scoped ComplexInnerProductSpace
variable (hd : 0<d) (m : ℝ) (b : Background)

def slice (n : ℕ) (e : ℝ) (k : TorusMode) : Pair :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4,
    (freeDiracPropagator m (boxMomentum d k) j a) • embed hd i (a,k) (col hd b n e i j k)

def spinCost (m : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ _ : Fin 4, m⁻¹*cost n i j

def total (n : ℕ) (e : ℝ) := ∑' k, slice hd m b n e k

def source (e : ℝ) := total hd m b 0 e - total hd m b 0 0

theorem slice_deriv (n : ℕ) (e : ℝ) (k : TorusMode) :
    HasDerivAt (fun t => slice hd m b n t k) (slice hd m b (n+1) e k) e := by
  unfold slice
  apply HasDerivAt.fun_sum; intro i _
  apply HasDerivAt.fun_sum; intro j _
  apply HasDerivAt.fun_sum; intro a _
  exact (((embed hd i (a,k)).hasFDerivAt.comp_hasDerivAt e (col_deriv hd b n e i j k))).const_smul (freeDiracPropagator m (boxMomentum d k) j a)

variable {m}

theorem spin_pos (hm : 0<m) (n : ℕ) : 0≤spinCost m n :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (cost_pos n i j)

theorem slice_bound (hm : 0<m) (n : ℕ) (K e : ℝ) (he : ‖e‖ ≤ K) (k : TorusMode) :
    ‖slice hd m b n e k‖ ≤ (spinCost m n * scale b K^(n+15)) * normalPacketWeight (boxMomentum d k) := by
  have bound : ‖freeDiracPropagator m (boxMomentum d k)‖ ≤ m⁻¹ := by
    rw [wilson_free_propagator_norm hm]
    apply inv_anti₀ hm
    exact (Real.le_sqrt hm.le (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  unfold slice spinCost
  simp_rw [Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum; intro i _
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum; intro j _
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum; intro a _
  rw [norm_smul]
  have h := (embed_exists hd i (a,k) (col hd b n e i j k)).choose_spec.1
  exact (mul_le_mul ((wilson_matrix_entry_le_opnorm ..).trans bound)
    (h.trans (col_bound hd b n e K he i j k)) (norm_nonneg _) (by positivity)).trans_eq
      (by unfold budget; ring)

theorem slice_sum (hm : 0<m) (n : ℕ) (e : ℝ) :
    Summable (fun k => slice hd m b n e k) :=
  ((packet_sum hd).mul_left (spinCost m n * scale b ‖e‖^(n+15))).of_norm_bounded
    (slice_bound hd b hm n ‖e‖ e le_rfl)

theorem total_deriv (hm : 0<m) (n : ℕ) (e : ℝ) :
    HasDerivAt (total hd m b n) (total hd m b (n+1) e) e := by
  let K := ‖e‖+1
  have he : e ∈ Metric.ball (0:ℝ) K := by simp [K,Metric.mem_ball]
  exact hasDerivAt_tsum_of_isPreconnected
    (g:=fun k t => slice hd m b n t k) (g':=fun k t => slice hd m b (n+1) t k)
    ((packet_sum hd).mul_left (spinCost m (n+1)*scale b K^((n+1)+15))) Metric.isOpen_ball
    (convex_ball (0:ℝ) K).isPreconnected (fun k t _ => slice_deriv hd m b n t k)
    (fun k t ht => slice_bound hd b hm _ _ _ (le_of_lt (by simpa [Metric.mem_ball] using ht)) k)
    he (slice_sum hd b hm n e) he

def weight (d m : ℝ) (n : ℕ) := spinCost m n * ∑' k, normalPacketWeight (boxMomentum d k)

theorem weight_pos (hm : 0<m) (n : ℕ) (d : ℝ) : 0≤weight d m n :=
  mul_nonneg (spin_pos hm _) (tsum_nonneg fun _ => by unfold normalPacketWeight; positivity)

theorem total_bound (hm : 0<m) (n : ℕ) (K e : ℝ) (he : ‖e‖ ≤ K) :
    ‖total hd m b n e‖ ≤ weight d m n * scale b K^(n+15) := by
  have hv := (packet_sum hd).mul_left (spinCost m n * scale b K^(n+15))
  have hw := slice_bound hd b hm n K e he
  have hn : Summable (fun k => ‖slice hd m b n e k‖) := hv.of_nonneg_of_le (fun _ => norm_nonneg _) hw
  apply ((norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hw hv)).trans
  rw [tsum_mul_left,weight]
  exact le_of_eq (by ring)

theorem source_jet (hm : 0<m) (n : ℕ) :
    iteratedDeriv (n+1) (source hd m b) = total hd m b (n+1) := by
  induction n with
  | zero =>
    rw [iteratedDeriv_succ,iteratedDeriv_zero]
    exact funext fun e => ((total_deriv hd b hm 0 e).sub_const (total hd m b 0 0)).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun e => (total_deriv hd b hm (n+1) e).deriv

theorem source_smooth (hm : 0<m) : ContDiff ℝ (⊤:ℕ∞) (source hd m b) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  cases n with
  | zero =>
    rw [iteratedDeriv_zero]
    exact fun e => ((total_deriv hd b hm 0 e).sub_const (total hd m b 0 0)).differentiableAt
  | succ n =>
    rw [source_jet hd b hm n]
    exact fun e => (total_deriv hd b hm (n+1) e).differentiableAt

theorem source_cost (hm : 0<m) (n : ℕ) (K e : ℝ) (he : ‖e‖ ≤ K) :
    ‖iteratedDeriv n (source hd m b) e‖ ≤ 2*weight d m n*scale b K^(n+15) := by
  cases n with
  | zero =>
    rw [iteratedDeriv_zero,source,two_mul,add_mul]
    exact (norm_sub_le ..).trans (add_le_add (total_bound hd b hm 0 K e he)
      (total_bound hd b hm 0 K 0 (by simpa using (norm_nonneg _).trans he)))
  | succ n =>
    rw [source_jet hd b hm n,two_mul,add_mul]
    exact (total_bound hd b hm _ K e he).trans (le_add_of_nonneg_right
      (mul_nonneg (weight_pos hm _ _) (pow_nonneg (zero_le_one.trans (scale_one b K)) _)))

end UV.RelativeSoft.Chord
