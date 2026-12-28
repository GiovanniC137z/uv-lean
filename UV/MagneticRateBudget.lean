import UV.MagneticRateTrace

/-! Uniform bounds after summing the entire normal spectrum. The linear
factor n+1 in the reciprocal of the longest gap can be absorbed in any
strictly larger radius below the free horizontal decay rate. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


/-- A bounded perturbation of the normal generator on a horizontal
spectral fibre. The diffusivity is M times the identity minus W. -/
structure Medium where
  M : ℝ
  K : ℝ
  D : ℝ
  W : NOp
  norm_le : ‖W‖≤K
  margin : K<D
  decay : D<M

variable (m : Medium) {t T : ℝ}

theorem Medium.nn : 0≤m.K := (norm_nonneg _).trans m.norm_le

theorem Medium.pos : 0<m.D := m.nn.trans_lt m.margin

theorem Medium.center : 0<m.M := m.pos.trans m.decay

theorem Medium.op_est (ht : 0<t) (n : ℕ) : ‖ordered m.W n t‖≤1*m.D^n := by
  rw [one_mul]
  exact ((ordered_bounds m.norm_le n).2 t ht).trans (pow_le_pow_left₀ m.nn m.margin.le n)

theorem enlarge {K D : ℝ} (hp : 0≤K) (h : K<D) (n : ℕ) :
    ((n:ℝ)+1)*K^n≤D/(D-K)*D^n := by
  have hn : 0<D-K := sub_pos.mpr h
  have h' : ((n:ℝ)+1)*K^n*(D-K)≤D^(n+1) := by
    have hb := Finset.single_le_sum
      (f:=fun i => (D-K)^i*K^(n+1-i)*((n+1).choose i:ℝ))
      (fun i (_ : i∈Finset.range (n+1+1)) => by positivity)
      (show 1∈Finset.range (n+1+1) from Finset.mem_range.mpr (by omega))
    dsimp only at hb
    rw [←add_pow,sub_add_cancel,pow_one,Nat.add_sub_cancel,Nat.choose_one_right,
      Nat.cast_add_one] at hb
    exact (by ring : ((n:ℝ)+1)*K^n*(D-K)=(D-K)*K^n*((n:ℝ)+1)).trans_le hb
  rw [div_mul_eq_mul_div,le_div_iff₀ hn,←pow_succ']
  exact h'

theorem multiplicity_local (hT : 0<T) :
    ∃ C : ℝ,0<C ∧ ∀ s,0<s → s≤T → s*mult s≤C := by
  obtain ⟨δ,hδ,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((multiplicity shiftBasis).eventually (gt_mem_nhds (by norm_num : (1:ℝ)/10<1)))
  refine ⟨max 1 (T*mult δ),lt_max_of_lt_left zero_lt_one,?_⟩
  intro s hs hsT
  rcases lt_or_ge s δ with h|h
  · exact (show s*mult s<1 from hu ⟨hs,h⟩).le.trans (le_max_left _ _)
  exact (mul_le_mul hsT (mult_antitone hδ h) (mult_nonneg hs) hT.le).trans (le_max_right _ _)

theorem gap_est {C : ℝ} (hc : 0<C) (h : ∀ s,0<s → s≤T → s*mult s≤C)
    (ht : 0<t) (htu : t≤T) (n : ℕ) :
    mult (gap n t)*m.K^n ≤ (C*(m.D/(m.D-m.K)))/t*m.D^n := by
  have hn : 0<(n:ℝ)+1 := by positivity
  have hg := gap_pos n ht
  have hu : gap n t ≤ t := div_le_self ht.le (by simp)
  have hb := (le_div_iff₀ hg).mpr ((mul_comm _ _).trans_le (h _ hg (hu.trans htu)))
  apply (mul_le_mul_of_nonneg_right hb (pow_nonneg m.nn n)).trans
  calc
    _ = C/t*(((n:ℝ)+1)*m.K^n) := by unfold gap;field_simp
    _ ≤ C/t*(m.D/(m.D-m.K)*m.D^n) :=
      mul_le_mul_of_nonneg_left (enlarge m.nn m.margin n) (by positivity)
    _ = _ := by ring

def entry (A : NOp) (i : ModeIndex) := ⟪modes i,A (modes i)⟫_ℂ

def tr (A : NOp) := ∑' i,entry A i

theorem basis_est (hT : 0<T) :
    ∃ B : ℝ,0<B ∧ ∀ t,0<t → t≤T → ∀ n,
      basisTrace (ordered m.W n t) (B/t*m.D^n) := by
  obtain ⟨C,hC,h⟩ := multiplicity_local hT
  have hp := m.pos
  have hd := sub_pos.mpr m.margin
  refine ⟨C*(m.D/(m.D-m.K)),by positivity,?_⟩
  intro t ht hT n
  apply ((ordered_cost m.norm_le n t ht).mono (gap_est m hC h ht hT n)).diagonal
  positivity

theorem trace_est (hT : 0<T) :
    ∃ B : ℝ,0<B ∧ ∀ t,0<t → t≤T → ∀ n,
      dominates (ordered m.W n t) (B/t*m.D^n) := by
  letI := mode_countable
  obtain ⟨B,hB,h⟩ := basis_est m hT
  exact ⟨B,hB,fun t ht hT n => (h t ht hT n _ modes).1⟩

theorem dominates.trace_le {A : NOp} {c : ℝ} (h : dominates A c) : ‖tr A‖ ≤ c :=
  (norm_tsum_le_tsum_norm h.1).trans h.2

theorem trace_zero (ht : 0<t) :
    tr (normalModeHeat t)=(mult t : ℂ) := by
  have h (i : ModeIndex) : entry (normalModeHeat t) i=(exp (-t*modeRate i):ℂ) := by
    rw [entry,heat_on_mode ht,inner_smul_right,inner_self_eq_norm_sq_to_K,
      modes.orthonormal.norm_eq_one]
    simp
  simp_rw [tr,h]
  rw [←Complex.ofReal_tsum,(canonical_trace ht).tsum_eq]

end UV.HorizontalField
