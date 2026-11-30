import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The onsite vacuum and pair slot of the optical hopping Hamiltonian.
The comparison holds along each radial path with a time-dependent hopping magnitude. -/

noncomputable section

namespace UV.OpticalPairVolume

open Set Real

/-- Coefficients in the fixed slot basis in which the Hamiltonian has
diagonal entries zero and twice the mass, and off-diagonal entries minus the hop. -/
structure PairEvolution (m T : ℝ) (b : ℝ → ℝ) where
  vacuum : ℝ → ℝ
  pair : ℝ → ℝ
  vacuum_zero : vacuum 0 = 1
  pair_zero : pair 0 = 0
  continuous_vacuum : ContinuousOn vacuum (Icc 0 T)
  continuous_pair : ContinuousOn pair (Icc 0 T)
  deriv_vacuum : ∀ t ∈ Ioo 0 T, HasDerivAt vacuum (b t * pair t) t
  deriv_pair : ∀ t ∈ Ioo 0 T, HasDerivAt pair (b t * vacuum t - 2*m*pair t) t

private theorem mono_of_rate {T : ℝ} {f g : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Ioo 0 T, 0 ≤ g t) : MonotoneOn f (Icc 0 T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hd t ht).deriv]
    exact hg _ ht

theorem PairEvolution.positive_slot {m T : ℝ} {b : ℝ → ℝ}
    (P : PairEvolution m T b) (hm : 0 ≤ m) (hb : ∀ t ∈ Ioo 0 T, 0 ≤ b t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 1 ≤ P.vacuum t ∧ 0 ≤ P.pair t := by
  have hT := ht.1.trans ht.2
  have dcone (u : ℝ) (hu : u ∈ Ioo 0 T) :
      HasDerivAt (fun s => P.vacuum s ^ 2 - P.pair s ^ 2) (4*m*P.pair u^2) u := by
    convert ((P.deriv_vacuum u hu).pow 2).sub ((P.deriv_pair u hu).pow 2) using 1
    ring
  have cone := mono_of_rate ((P.continuous_vacuum.pow 2).sub (P.continuous_pair.pow 2))
    dcone (fun u _ => by positivity)
  have bound (u : ℝ) (hu : u ∈ Icc 0 T) : 1 ≤ P.vacuum u ^ 2 - P.pair u ^ 2 := by
    simpa [P.vacuum_zero, P.pair_zero] using cone (left_mem_Icc.mpr hT) hu hu.1
  have pos (u : ℝ) (hu : u ∈ Icc 0 T) : 0 < P.vacuum u := by
    by_contra! hn
    obtain ⟨s, hs, hz⟩ := intermediate_value_Icc' hu.1
      (P.continuous_vacuum.mono (Icc_subset_Icc_right hu.2))
      (show (0 : ℝ) ∈ Icc (P.vacuum u) (P.vacuum 0) from ⟨hn, by rw [P.vacuum_zero]; norm_num⟩)
    have hh := bound s ⟨hs.1, hs.2.trans hu.2⟩
    rw [hz] at hh
    nlinarith [sq_nonneg (P.pair s)]
  have de (u : ℝ) : HasDerivAt (fun s : ℝ => exp (2*m*s)) (exp (2*m*u)*(2*m)) u := by
    simpa using ((hasDerivAt_id u).const_mul (2*m)).exp
  have dy (u : ℝ) (hu : u ∈ Ioo 0 T) : HasDerivAt (fun s => exp (2*m*s)*P.pair s)
      (exp (2*m*u)*(b u*P.vacuum u)) u := by
    convert (de u).mul (P.deriv_pair u hu) using 1
    ring
  have hel : Continuous (fun s : ℝ => exp (2*m*s)) := by fun_prop
  have mono := mono_of_rate (hel.continuousOn.mul P.continuous_pair) dy
    (fun u hu => mul_nonneg (exp_nonneg _) (mul_nonneg (hb _ hu) (pos _ ⟨hu.1.le, hu.2.le⟩).le))
  have hy := mono (left_mem_Icc.mpr hT) ht ht.1
  simp only [P.pair_zero, mul_zero] at hy
  refine ⟨?_, nonneg_of_mul_nonneg_right hy (exp_pos _)⟩
  by_contra! h
  nlinarith [bound t ht, sq_nonneg (P.pair t), mul_pos (sub_pos.mpr h) (by linarith [pos t ht] : 0 < 1 + P.vacuum t)]

def slotEnergy (m B : ℝ) : ℝ := sqrt (m^2+B^2)

def frozenVacuum (m B t : ℝ) : ℝ :=
  exp (-m*t) * (cosh (slotEnergy m B*t) + m/slotEnergy m B*sinh (slotEnergy m B*t))

def frozenPair (m B t : ℝ) : ℝ :=
  exp (-m*t) * (B/slotEnergy m B*sinh (slotEnergy m B*t))

private theorem energy_pos {m : ℝ} (hm : 0 < m) (B : ℝ) : 0 < slotEnergy m B :=
  sqrt_pos.2 (by positivity)

private theorem frozen_derivatives {m : ℝ} (hm : 0 < m) (B t : ℝ) :
    HasDerivAt (frozenVacuum m B) (B * frozenPair m B t) t ∧
    HasDerivAt (frozenPair m B) (B * frozenVacuum m B t - 2*m*frozenPair m B t) t := by
  let E := slotEnergy m B
  have he : E ≠ 0 := (energy_pos hm B).ne'
  have he2 : E^2 = m^2+B^2 := sq_sqrt (by positivity)
  have de (c : ℝ) : HasDerivAt (fun s : ℝ => c*s) c t := by simpa using (hasDerivAt_id t).const_mul c
  constructor
  · convert (de (-m)).exp.mul ((de E).cosh.add ((de E).sinh.const_mul (m/E))) using 1
    change B * (exp (-m*t)*(B/E*sinh (E*t))) = _
    dsimp
    field_simp [he]
    linear_combination -(sinh (t*E))*he2
  · convert (de (-m)).exp.mul ((de E).sinh.const_mul (B/E)) using 1
    change B * (exp (-m*t)*(cosh (E*t)+m/E*sinh (E*t))) - 2*m*(exp (-m*t)*(B/E*sinh (E*t))) = _
    field_simp [he]
    ring

/-- Frozen-amplitude solution with the prescribed onsite-vacuum preparation. -/
def frozenEvolution {m : ℝ} (hm : 0 < m) (B T : ℝ) : PairEvolution m T (fun _ => B) where
  vacuum := frozenVacuum m B
  pair := frozenPair m B
  vacuum_zero := by simp [frozenVacuum]
  pair_zero := by simp [frozenPair]
  continuous_vacuum := (continuous_iff_continuousAt.mpr fun t => (frozen_derivatives hm B t).1.continuousAt).continuousOn
  continuous_pair := (continuous_iff_continuousAt.mpr fun t => (frozen_derivatives hm B t).2.continuousAt).continuousOn
  deriv_vacuum := fun t _ => (frozen_derivatives hm B t).1
  deriv_pair := fun t _ => (frozen_derivatives hm B t).2

/-- A time-dependent hop bounded below by a constant has at least the frozen
vacuum matrix element. This uses the coupled evolution for both amplitudes. -/
theorem PairEvolution.frozen_lower {m T B : ℝ} {b : ℝ → ℝ}
    (P : PairEvolution m T b) (hm : 0 < m) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Ioo 0 T, B ≤ b t) : frozenVacuum m B T ≤ P.vacuum T := by
  let X := frozenVacuum m B
  let Y := frozenPair m B
  let f (s : ℝ) := X (T-s) * P.vacuum s + Y (T-s) * P.pair s
  have df (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt f
      ((b s - B)*(Y (T-s)*P.vacuum s+X (T-s)*P.pair s)) s := by
    have du : HasDerivAt (fun t : ℝ => T-t) (-1) s := by simpa using (hasDerivAt_const s T).sub (hasDerivAt_id s)
    have d := frozen_derivatives hm B (T-s)
    convert (((d.1.comp s du).mul (P.deriv_vacuum s hs)).add
      ((d.2.comp s du).mul (P.deriv_pair s hs))) using 1
    dsimp [X,Y]
    ring
  have cX : Continuous X := continuous_iff_continuousAt.mpr fun t => (frozen_derivatives hm B t).1.continuousAt
  have cY : Continuous Y := continuous_iff_continuousAt.mpr fun t => (frozen_derivatives hm B t).2.continuousAt
  have ct : Continuous (fun s : ℝ => T-s) := by fun_prop
  have cf : ContinuousOn f (Icc 0 T) :=
    ((cX.comp ct).continuousOn.mul P.continuous_vacuum).add ((cY.comp ct).continuousOn.mul P.continuous_pair)
  have mono := mono_of_rate cf df (fun s hs => by
    have a := (frozenEvolution hm B T).positive_slot hm.le (fun _ _ => hB)
      (t := T-s) ⟨sub_nonneg.mpr hs.2.le, sub_le_self _ hs.1.le⟩
    have p := P.positive_slot hm.le (fun t ht => hB.trans (hb t ht)) (t := s) ⟨hs.1.le, hs.2.le⟩
    exact mul_nonneg (sub_nonneg.mpr (hb s hs))
      (add_nonneg (mul_nonneg a.2 (zero_le_one.trans p.1)) (mul_nonneg (zero_le_one.trans a.1) p.2)))
  simpa [f, X, Y, P.vacuum_zero, P.pair_zero, frozenVacuum, frozenPair] using
    mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT

/-- The logarithmic gain of a frozen slot has a uniform additive error even
at very large hopping. Its strictly positive value at any positive hop and time
also covers the scalar shell, where the lower hop stays fixed. -/
theorem frozen_log_bounds {m B T : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    T*B - (m*T + log 2) ≤ log (frozenVacuum m B T) ∧ log (frozenVacuum m B T) ≤ T*B := by
  let E := slotEnergy m B
  have he : 0 < E := energy_pos hm B
  have he2 : E^2 = m^2+B^2 := sq_sqrt (by positivity)
  have hme : m ≤ E := by nlinarith [sq_nonneg B]
  have hbe : B ≤ E := by nlinarith [sq_nonneg m]
  have hem : E ≤ m+B := by nlinarith [mul_nonneg hm.le hB]
  have hs := sinh_nonneg_iff.mpr (mul_nonneg he.le hT)
  have hx : 0 < frozenVacuum m B T := lt_of_lt_of_le zero_lt_one
    ((frozenEvolution hm B T).positive_slot hm.le (fun _ _ => hB) (right_mem_Icc.mpr hT)).1
  constructor
  · rw [le_log_iff_exp_le hx]
    calc
      exp (T*B - (m*T + log 2)) ≤ exp ((-m*T+E*T) - log 2) :=
        exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hbe hT])
      _ = exp (-m*T) * (exp (E*T)/2) := by rw [exp_sub, exp_add, exp_log (by norm_num : (0 : ℝ)<2)]; ring
      _ ≤ frozenVacuum m B T := by
        apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
        change exp (E*T)/2 ≤ cosh (E*T)+m/E*sinh (E*T)
        rw [cosh_eq]
        linarith [exp_pos (-(E*T)), mul_nonneg (div_nonneg hm.le he.le) hs]
  · rw [log_le_iff_le_exp hx]
    calc
      frozenVacuum m B T ≤ exp (-m*T) * (cosh (E*T)+sinh (E*T)) := by
        apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
        exact add_le_add_left (mul_le_of_le_one_left hs ((div_le_one he).mpr hme)) _
      _ = exp (-m*T + E*T) := by rw [cosh_add_sinh, exp_add]
      _ ≤ exp (T*B) := exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hem hT])

theorem frozen_strict_gain {m B T : ℝ} (hm : 0 < m) (hB : 0 < B) (hT : 0 < T) :
    1 < frozenVacuum m B T := by
  have c : Continuous (frozenVacuum m B) := continuous_iff_continuousAt.mpr
    fun t => (frozen_derivatives hm B t).1.continuousAt
  have inc : StrictMonoOn (frozenVacuum m B) (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) c.continuousOn
    rw [interior_Icc]
    intro t ht
    rw [(frozen_derivatives hm B t).1.deriv]
    exact mul_pos hB (mul_pos (exp_pos _) (mul_pos (div_pos hB (energy_pos hm B))
      (sinh_pos_iff.mpr (mul_pos (energy_pos hm B) ht.1))))
  simpa [frozenVacuum] using inc (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT

/-- A pathwise bound on both amplitudes for a hop with primitive A.
Applied to a finite product, integrating the sum of the hops bounds its logarithm. -/
theorem PairEvolution.pathwise_upper {m T : ℝ} {b A : ℝ → ℝ} (P : PairEvolution m T b)
    (hm : 0 ≤ m) (hT : 0 ≤ T) (hb : ∀ t ∈ Ioo 0 T, 0 ≤ b t)
    (hA : ContinuousOn A (Icc 0 T)) (dA : ∀ t ∈ Ioo 0 T, HasDerivAt A (b t) t) :
    P.vacuum T + P.pair T ≤ exp (A T - A 0) := by
  let f (s : ℝ) := -(exp (-A s)*(P.vacuum s+P.pair s))
  have cf : ContinuousOn f (Icc 0 T) :=
    ((Real.continuous_exp.comp_continuousOn hA.neg).mul (P.continuous_vacuum.add P.continuous_pair)).neg
  have df (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt f (exp (-A s)*(2*m*P.pair s)) s := by
    convert (((dA s hs).neg.exp).mul ((P.deriv_vacuum s hs).add (P.deriv_pair s hs))).neg using 1
    simp only [Pi.neg_apply, Pi.add_apply]
    ring
  have mono := mono_of_rate cf df (fun s hs => by
    exact mul_nonneg (exp_nonneg _) (mul_nonneg (by positivity)
      (P.positive_slot hm hb (t := s) ⟨hs.1.le, hs.2.le⟩).2))
  have h := mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [f, P.vacuum_zero, P.pair_zero, add_zero, mul_one, neg_le_neg_iff] at h
  have h' := mul_le_mul_of_nonneg_left h (exp_nonneg (A T))
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, ← exp_add, ← sub_eq_add_neg] at h'
  exact h'

end UV.OpticalPairVolume
