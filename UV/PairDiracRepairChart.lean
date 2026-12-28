import UV.PairDiracRepairScale

/-! Uniform jet bounds on the closed chart, including its boundary at spatial infinity. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace ENNReal
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

def rim : Set Z := Icc (0:ℝ) 1 ×ˢ Metric.sphere (0:K) 1

theorem rim_inside : rim ⊆ outside := by
  intro z hz
  have h : ‖z.2‖ = 1 := by simpa [Metric.mem_sphere] using hz.2
  exact norm_pos_iff.mp (h.symm ▸ (by norm_num : (0:ℝ) < 1) : 0 < ‖z.2‖)

theorem finite_shell_bound (m : ℝ) {τ : ℝ} (hτ : 0<τ) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ j : ℕ, j ≤ n → ∀ z ∈ rim,
      ‖iteratedFDerivWithin ℝ j (shell m τ) outside z‖ ≤ C := by
  have hc : IsCompact rim := isCompact_Icc.prod (isCompact_sphere _ _)
  have hn (j : ℕ) := hc.exists_bound_of_continuousOn
    (((shell_smooth m hτ).continuousOn_iteratedFDerivWithin
      (m := j) (by exact_mod_cast le_top) outside_open.uniqueDiffOn).mono rim_inside)
  induction n with
  | zero =>
    obtain ⟨C,hC⟩ := hn 0
    refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun j hj z hz => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact (hC z hz).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨C,hC,hd⟩ := ih
    obtain ⟨D,hD⟩ := hn (n+1)
    refine ⟨max C D,hC.trans_le (le_max_left _ _),fun j hj z hz => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|hs
    · exact (hD z hz).trans (le_max_right _ _)
    · exact (hd j (by omega) z hz).trans (le_max_left _ _)

def planeMap (s : ℝ) : K →L[ℝ] Z := s • ContinuousLinearMap.inr ℝ ℝ K

theorem planeMap_apply (s : ℝ) (k : K) : planeMap s k = (0,s • k) := by
  simp [planeMap]

theorem zoom_smooth (s : ℝ) : ContDiff ℝ ∞ (zoom s) :=
  contDiff_const.prodMk (contDiff_const.smul contDiff_id)

theorem zoom_d (s : ℝ) : fderiv ℝ (zoom s) = fun _ => planeMap s := by
  have he : zoom s = fun k => (s,(0:K)) + planeMap s k := by
    funext k
    rw [planeMap_apply]
    simp [zoom]
  rw [he]
  funext k
  exact (((planeMap s).hasFDerivAt).const_add _).fderiv

theorem zoom_bound {s : ℝ} (hs : 0≤s) (k : K) (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (zoom s) k‖ ≤ s^i := by
  obtain _|j := i
  · omega
  rw [←norm_iteratedFDeriv_fderiv,zoom_d]
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_one]
    refine ContinuousLinearMap.opNorm_le_bound _ hs (fun x => ?_)
    simp [planeMap_apply,Prod.norm_def,norm_smul,Real.norm_of_nonneg hs,
      mul_nonneg hs (norm_nonneg x)]
  | succ j =>
    rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
    exact pow_nonneg hs _

end UV.FixedShell
