import UV.OpticalPairDyson
import UV.ContinueOrderedTorusShell

/-! An explicit cubic-torus momentum shell on a common moving radial trajectory.
The scalar and derivative pair slots use the same radius and the same slab. -/

noncomputable section
namespace UV.OpticalPairVolume
open UV.SectorPlane Real Set

/-- Positive octant cube inside the target annulus, with distinct reciprocal momenta. -/
def shellMode (N : ℕ) : (Fin 3 → Fin N) ↪ OrderedHopWinding where
  toFun j i := (N : ℤ)+(j i).val
  inj' := by
    intro j k h
    funext i
    have e := congrFun h i
    change (N : ℤ)+(j i).val = N+(k i).val at e
    exact Fin.ext (by exact_mod_cast add_left_cancel e)

/-- The norm of the physical reciprocal momentum stays within a factor four
of K when the lattice spacing h is at most K/2. -/
theorem shell_mode_norm {h K : ℝ} (hh : 0 < h) (hK : 2*h ≤ K)
    (j : Fin 3 → Fin ⌊K/h⌋₊) :
    let k := orderedTorusMomentum (fun _ => h) (shellMode ⌊K/h⌋₊ j)
    K/2 ≤ ‖k‖ ∧ ‖k‖ ≤ 4*K := by
  let N := ⌊K/h⌋₊
  let k := orderedTorusMomentum (fun _ => h) (shellMode N j)
  have hp : 0 < K := by linarith
  have lo : (N : ℝ)*h ≤ K := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hp.le hh.le))
  have hi : K < ((N : ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  have hj (i : Fin 3) : 0 ≤ (j i).val ∧ ((j i).val : ℝ) ≤ (N : ℝ) :=
    ⟨Nat.zero_le _, by exact_mod_cast (j i).isLt.le⟩
  have coord (i : Fin 3) : k i = h*((N:ℝ)+(j i).val) := by
    change h * (((N : ℤ)+(j i).val : ℤ) : ℝ) = _
    push_cast
    rfl
  have hc (i : Fin 3) : K/2 ≤ k i ∧ k i ≤ 2*K := by
    rw [coord, mul_add]
    have lower : 0 ≤ h*((j i).val:ℝ) := by positivity
    have upper := mul_le_mul_of_nonneg_left (hj i).2 hh.le
    constructor <;> nlinarith only [lo,hi,lower,upper,hK]
  have hn : ‖k‖^2 ≤ 3*(2*K)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 3, (2*K)^2 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs, sq_abs]
        exact pow_le_pow_left₀ (by linarith [(hc i).1]) (hc i).2 2
      _ = _ := by simp
  refine ⟨(hc 0).1.trans ((le_abs_self _).trans (PiLp.norm_apply_le k 0)), ?_⟩
  change ‖k‖ ≤ 4*K
  nlinarith [sq_nonneg K, norm_nonneg k]

/-- Express the number of distinct shell modes in the spatial period L.
In the normalized cubic box V = L³. -/
theorem shell_mode_count {L K : ℝ} (hL : 0 < L) (hK : 2*(2*π/L) ≤ K) :
    (L*K/(4*π))^3 ≤ (Fintype.card (Fin 3 → Fin ⌊K/(2*π/L)⌋₊) : ℝ) := by
  let h := 2*π/L
  have hh : 0<h := by dsimp [h]; positivity
  have hp : 2*h ≤ K := hK
  have hf := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (K/h))
  have e : L*K/(4*π) = K/(2*h) := by dsimp [h]; field_simp; ring
  have q : K/(2*h) ≤ (⌊K/h⌋₊ : ℝ) := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hf,hp])
  have hKpos : 0 < K := by linarith
  rw [e]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity : 0≤K/(2*h)) q 3

/-- Spatial singular value on the scalar (d=0) or derivative (d=1) spin slot. -/
def opticalHop (v κ α : ℝ) (d : ℕ) (k : Spatial) (r : ℝ) : ℝ :=
  |v| * ‖k‖^d * exp (-(κ*r^α*‖k‖^2))

/-- The width factor on a path with r ≤ 2δ is uniform across the entire shell.
It has no dependence on the number of modes or the shared radius. -/
theorem optical_shell_hop {κ α δ r : ℝ} (hκ : 0 ≤ κ) (ha : 0 < α) (hd : 0 < δ)
    (hr : 0 ≤ r) (hcap : r ≤ 2*δ) {k : Spatial}
    (hl : δ^(-α/2)/2 ≤ ‖k‖) (hu : ‖k‖ ≤ 4*δ^(-α/2)) (v : ℝ) (d : ℕ) :
    |v| * (δ^(-α/2)/2)^d*exp (-(16*κ*2^α)) ≤ opticalHop v κ α d k r := by
  have hpow : δ^α*(δ^(-α/2))^2=1 := by
    rw [← rpow_mul_natCast hd.le, ← rpow_add hd]
    norm_num
  have hnorm := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hrad := rpow_le_rpow hr hcap ha.le
  rw [mul_rpow (by norm_num : (0:ℝ)≤2) hd.le] at hrad
  have prod := mul_le_mul hrad hnorm (sq_nonneg _) (by positivity : 0≤(2:ℝ)^α*δ^α)
  have s : r^α*‖k‖^2 ≤ 16*2^α := prod.trans_eq (by linear_combination 16*(2:ℝ)^α*hpow)
  apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl d) (abs_nonneg _))
  · apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left s hκ]
  · exact exp_nonneg _
  · positivity

private theorem uniform_frozen_gain {m T C : ℝ} (hm : 0 < m) (hT : 0 < T) (hC : 0 < C) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, 1 ≤ x → a*x ≤ log (frozenVacuum m (C*x) T) := by
  let D := max 1 (2*(m*T+log 2)/(T*C))
  let F := log (frozenVacuum m C T)
  have hF : 0 < F := log_pos (frozen_strict_gain hm hC hT)
  have hD : (1 : ℝ) ≤ D := le_max_left ..
  have dpos : 0 < D := zero_lt_one.trans_le hD
  have hlarge : 2*(m*T+log 2) ≤ D*(T*C) := (div_le_iff₀ (mul_pos hT hC)).mp (le_max_right ..)
  refine ⟨min (F/D) (T*C/2), lt_min (div_pos hF dpos) (by positivity), ?_⟩
  intro x hx
  have hx0 := zero_lt_one.trans_le hx
  by_cases h : x ≤ D
  · have mono : frozenVacuum m C T ≤ frozenVacuum m (C*x) T :=
      (frozenEvolution hm (C*x) T).frozen_lower hm hT.le hC.le
        (fun _ _ => le_mul_of_one_le_right hC.le hx)
    have hlog := log_le_log (zero_lt_one.trans (frozen_strict_gain hm hC hT)) mono
    calc
      _ ≤ (F/D)*x := mul_le_mul_of_nonneg_right (min_le_left ..) hx0.le
      _ ≤ (F/D)*D := mul_le_mul_of_nonneg_left h (div_nonneg hF.le dpos.le)
      _ = F := div_mul_cancel₀ _ dpos.ne'
      _ ≤ _ := hlog
  · have cost := (frozen_log_bounds hm (mul_pos hC hx0).le hT.le).1
    apply (mul_le_mul_of_nonneg_right (min_le_right ..) hx0.le).trans
    nlinarith only [cost, hlarge, mul_le_mul_of_nonneg_right (le_of_not_ge h) (mul_pos hT hC).le]

/-- A finite explicit shell of distinct spin slots grows with spatial volume and
the correct radial power, even on an arbitrary continuous path in the annulus.
The scalar and one-derivative cases correspond to d=0 and d=1. -/
theorem annular_shell_gain {m T v κ α : ℝ} (hm : 0 < m) (hT : 0 < T) (hv : v ≠ 0)
    (hk : 0 ≤ κ) (ha : 0 < α) (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {L δ : ℝ}, 0 < L → 0 < δ →
      let K := δ^(-α/2)
      let h := 2*π/L
      1 ≤ K → 2*h ≤ K → ∀ r : ℝ → ℝ, ContinuousOn r (Icc 0 T) →
      (∀ t ∈ Icc 0 T, r t ∈ Icc δ (2*δ)) →
      let mode := fun j : Fin 3 → Fin ⌊K/h⌋₊ => orderedTorusMomentum (fun _ => h) (shellMode _ j)
      let b := fun j t => opticalHop v κ α d (mode j) (r t)
      c*L^3*K^(3+d) ≤ log (∏ j, (timeOrderedSlot m (b j) T).1) := by
  let C := |v| / (2:ℝ)^d * exp (-(16*κ*2^α))
  have hC : 0 < C := mul_pos (div_pos (abs_pos.mpr hv) (by positivity)) (exp_pos _)
  obtain ⟨a,ha0,gain⟩ := uniform_frozen_gain hm hT hC
  refine ⟨a/(4*π)^3, by positivity, ?_⟩
  intro L δ hL hd K h hK hLk r hr hcap mode b
  have hh : 0 < h := by dsimp [h]; positivity
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have Bpos : 0 < C*K^d := mul_pos hC (pow_pos hKpos _)
  have low (j : Fin 3 → Fin ⌊K/h⌋₊) (t : ℝ) (ht : t ∈ Ioo 0 T) : C*K^d ≤ b j t := by
    have q := shell_mode_norm hh hLk j
    have ht' := hcap t ⟨ht.1.le,ht.2.le⟩
    have z := optical_shell_hop hk ha hd (hd.le.trans ht'.1) ht'.2 q.1 q.2 v d
    apply le_trans (le_of_eq _) z
    dsimp [C,K]
    rw [div_pow]
    ring
  have bc (j : Fin 3 → Fin ⌊K/h⌋₊) : ContinuousOn (b j) (Icc 0 T) := by
    have p : ContinuousOn (fun t => r t ^ α) (Icc 0 T) :=
      hr.rpow_const fun t ht => Or.inl (hd.trans_le (hcap t ht).1).ne'
    exact continuousOn_const.mul (continuous_exp.comp_continuousOn ((continuousOn_const.mul p).mul continuousOn_const).neg)
  have F := (finite_shell_vacuum hm hT.le b (fun _ => C*K^d) (fun _ => Bpos.le) bc low).2.1
  have count := shell_mode_count hL hLk
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3 → Fin ⌊K/h⌋₊)))
    (fun _ _ => gain (K^d) (one_le_pow₀ hK))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum F
  apply le_trans _ (sum.trans F)
  calc
    _ = (L*K/(4*π))^3*(a*K^d) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right count (mul_nonneg ha0.le (pow_nonneg hKpos.le _))

end UV.OpticalPairVolume
