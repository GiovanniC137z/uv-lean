import UV.MagneticRateMoments

/-! An absolute diagonal estimate stable under multiplication on both
sides. In the integral of each ordered product at least one interval has
length t/(n+1) or more. Its trace is the only trace needed in the bound. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ThermalPair.Duhamel (NuclearCost diagonalTrace_integral)

def dominates (P : NOp) (c : ℝ) :=
  Summable (fun i => ‖⟪modes i,P (modes i)⟫_ℂ‖) ∧
    (∑' i,‖⟪modes i,P (modes i)⟫_ℂ‖) ≤ c

def cost (P : NOp) (c : ℝ) :=
  ∀ L R : NOp, dominates (L*P*R) (‖L‖*c*‖R‖)

variable {W P : NOp} {K t u c d : ℝ}

theorem cost.mono (h : cost P c) (hle : c≤d) : cost P d := by
  intro L R
  exact ⟨(h L R).1,(h L R).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) (norm_nonneg _))⟩

theorem cost.right (h : cost P c) (hc : 0≤c) (Q : NOp) : cost (P*Q) (c*‖Q‖) := by
  intro L R
  rw [←mul_assoc,mul_assoc (L*P)]
  refine ⟨(h L (Q*R)).1,(h L (Q*R)).2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity :
    0≤‖L‖*c)).trans_eq (by ring)

theorem cost.left (h : cost P c) (hc : 0≤c) (Q : NOp) : cost (Q*P) (‖Q‖*c) := by
  intro L R
  rw [←mul_assoc]
  refine ⟨(h (L*Q) R).1,(h (L*Q) R).2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_mul_le _ _) hc)
    (norm_nonneg R)).trans_eq (by ring)

theorem cost.scale (h : cost P c) (a : ℝ) (ha : 0≤a) : cost (a • P) (a*c) := by
  intro L R
  have ⟨hs,hb⟩ := h L R
  unfold dominates
  simp only [mul_smul_comm,smul_mul_assoc,ContinuousLinearMap.smul_apply,←Complex.coe_smul,
    inner_smul_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha]
  rw [tsum_mul_left]
  exact ⟨hs.mul_left _,(mul_le_mul_of_nonneg_left hb ha).trans_eq (by ring)⟩

theorem cost.integral {F : ℝ → NOp} {B : ℝ → ℝ}
    (hi : Integrable F unitTime) (hb : Integrable B unitTime)
    (h : ∀ᵐ u ∂unitTime,cost (F u) (B u)) :
    cost (∫ u,F u ∂unitTime) (∫ u,B u ∂unitTime) := by
  letI : SMulCommClass ℝ NOp NOp := ⟨fun r A B => by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.smul_apply]
    exact (A.map_smul_of_tower r (B x)).symm⟩
  letI : IsScalarTower ℝ NOp NOp := ⟨fun _ _ _ => rfl⟩
  letI := mode_countable
  intro L R
  have hi' := hi.const_mul L
  have hh := diagonalTrace_integral modes (hi'.mul_const R)
    ((hb.const_mul ‖L‖).mul_const ‖R‖) (h.mono fun _ hu => hu L R)
  rw [integral_mul_const_of_integrable hi',integral_const_mul_of_integrable hi,
    integral_mul_const,integral_const_mul] at hh
  exact ⟨hh.1,hh.2.2⟩

theorem cost.diagonal (h : cost P c) (hc : 0≤c) : dominates P c := by
  have hn : ‖(1:NOp)‖≤1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have hh := h 1 1
  simp only [one_mul,mul_one] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hn hc) hn (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem cost_heat (ht : 0<t) : cost (normalModeHeat t) (mult t) :=
  fun L R => ((heat_nuclear_cost ht).sandwich L R).diagonal modes

def gap (n : ℕ) (t : ℝ) := t/(n+1:ℝ)

theorem gap_pos (n : ℕ) (ht : 0<t) : 0<gap n t := by unfold gap;positivity

theorem gap_cases (n : ℕ) (t u : ℝ) :
    gap (n+1) t≤t-t*u ∨ gap (n+1) t ≤ gap n (t*u) := by
  simp only [gap,Nat.cast_add_one]
  rw [div_le_iff₀ (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  by_cases h : t≤(t-t*u)*((n+1:ℝ)+1)
  · exact .inl h
  exact .inr (by linarith)

theorem product_cost (hW : ‖W‖≤K) (n : ℕ) (ht : 0<t) (hu : u ∈ Ioo (0:ℝ) 1)
    (h : ∀ s,0<s → cost (ordered W n s) (mult (gap n s)*K^n)) :
    cost (normalModeHeat (t-t*u)*W*ordered W n (t*u)) (mult (gap (n+1) t)*K^(n+1)) := by
  have hK : 0≤K := (norm_nonneg _).trans hW
  have hx := mul_pos ht hu.1
  have hg := gap_pos (n+1) ht
  have hc := mult_nonneg hg
  rcases gap_cases n t u with a|a
  · have q := (cost_heat (early ht hu)).mono (mult_antitone hg a)
    apply ((q.right hc W).right (mul_nonneg hc (norm_nonneg _)) _).mono
    rw [mul_assoc,pow_succ']
    exact mul_le_mul_of_nonneg_left (mul_le_mul hW ((ordered_bounds hW n).2 _ hx)
      (norm_nonneg _) hK) hc
  have q := (h _ hx).mono (mul_le_mul_of_nonneg_right (mult_antitone hg a)
    (pow_nonneg hK n))
  apply (q.left (mul_nonneg hc (pow_nonneg hK _)) _).mono
  have hb : ‖normalModeHeat (t-t*u)*W‖≤K :=
    (norm_mul_le _ _).trans ((mul_le_mul (normalModeHeat_contracts _) hW
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [pow_succ']
  exact (mul_le_mul_of_nonneg_right hb (mul_nonneg hc (pow_nonneg hK _))).trans_eq (by ring)

theorem ordered_cost (hW : ‖W‖≤K) (n : ℕ) :
    ∀ t,0<t → cost (ordered W n t) (mult (gap n t)*K^n) := by
  induction n with
  | zero => intro t ht;simpa [ordered,gap] using cost_heat ht
  | succ n ih =>
    intro t ht
    have hb := (density_int n).mul_const (mult (gap (n+1) t)*K^(n+1))
    have h := cost.integral (insert_int W n ht) hb
    rw [integral_mul_const,density_one,one_mul] at h
    apply h
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u hu
    exact (product_cost hW n ht hu ih).scale _ (density_pos n hu.1).le

end UV.HorizontalField
