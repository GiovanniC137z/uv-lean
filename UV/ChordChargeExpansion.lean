import UV.ChordChargeWindow

/-! From a shrinking-interval exponential estimate to an integrated
asymptotic expansion. The input estimates for the particular physical
density are separate from the radial argument. -/
noncomputable section
namespace UV.HeatLinkDeterminant
open Real MeasureTheory Set Filter
open scoped Topology ContDiff Asymptotics

theorem charge_exponential_power (d : ℝ) {c γ : ℝ} (hc : 0<c) (hg : 0<γ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Ioc (0:ℝ) 1, exp (-(c*r^(-γ))) ≤ C*r^d := by
  obtain ⟨n,hn⟩ := exists_nat_gt (d/γ)
  refine ⟨(n.factorial:ℝ)/c^n,by positivity,?_⟩
  intro r hr
  have hr0 := hr.1
  have h := pow_mul_exp_neg_le hc (Real.rpow_nonneg hr0.le (-γ)) n
  rw [←Real.rpow_mul_natCast hr0.le,neg_mul,Real.rpow_neg hr0.le,inv_mul_le_iff₀
    (Real.rpow_pos_of_pos hr0 _),mul_comm (r^(γ*(n:ℝ)))] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr0 hr.2 ((div_lt_iff₀' hg).mp hn).le) (by positivity))

theorem charge_remainder_small (N : ℕ) {p B : ℝ} (hp : (N:ℝ)<p) (R : ℝ → ℂ)
    (bound : ∀ e, |e|≤1 → ‖R e‖ ≤ B*|e|^(N+1)+(N+2:ℝ)*B*|e|^p) :
    R =o[𝓝 0] (fun e : ℝ => |e|^N) := by
  have h : Continuous (fun e : ℝ => B*|e|+(N+2:ℝ)*B*|e|^(p-(N:ℝ))) := by
    exact (continuous_const.mul continuous_abs).add
      (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (sub_pos.mpr hp).le)))
  apply Asymptotics.isLittleO_iff.mpr
  intro ε he
  have h0 : B*|(0:ℝ)|+(N+2:ℝ)*B*|(0:ℝ)|^(p-(N:ℝ)) < ε := by
    simp [Real.zero_rpow (sub_pos.mpr hp).ne',he]
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds h0),
    (continuous_abs.continuousAt (x:=(0:ℝ))).eventually
      (gt_mem_nhds (by norm_num : |(0:ℝ)|<1))] with e hlt h1
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ |e|^N)]
  apply (bound e (le_of_lt h1)).trans
  have hh : |e|^p = |e|^(p-(N:ℝ))*|e|^N := by
    rw [←Real.rpow_natCast,←Real.rpow_add_of_nonneg (abs_nonneg e)
      (sub_pos.mpr hp).le (Nat.cast_nonneg _),sub_add_cancel]
  rw [hh,pow_succ]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_of_lt hlt) (pow_nonneg (abs_nonneg e) N))
  exact le_of_eq (by ring)

/-- The constants and exponents in the exponential bounds may depend on
the derivative order. Only finitely many are needed for this expansion. -/
theorem weak_charge_expansion (F : ℝ → ℝ → ℂ) (N : ℕ)
    {l d M : ℝ} (hl : 0<l) (hd : 0≤d) (order : (N:ℝ)<(d+1)/l)
    (smooth : ∀ r ∈ Ioc (0:ℝ) 1, ContDiff ℝ ∞ (F r))
    (size : ∀ r ∈ Ioc (0:ℝ) 1, ∀ e : ℝ, |e|≤1 → ‖F r e‖ ≤ M*r^d)
    (cap : ∀ k : ℕ, ∃ c γ C : ℝ, 0<c ∧ 0<γ ∧ 0≤C ∧
      ∀ r ∈ Ioc (0:ℝ) 1, ∀ x : ℝ, |x| ≤ r^l →
      ‖iteratedDeriv k (F r) x‖ ≤ C*exp (-(c*r^(-γ))))
    (meas : ∀ e, AEStronglyMeasurable (fun r => F r e) (volume.restrict (Ioc (0:ℝ) 1)))
    (jets : ∀ k ≤ N, AEStronglyMeasurable (fun r => iteratedDeriv k (F r) 0)
      (volume.restrict (Ioc (0:ℝ) 1))) :
    let c := fun k : ℕ => (k.factorial:ℝ)⁻¹ • (∫ r in Ioc (0:ℝ) 1, iteratedDeriv k (F r) 0)
    let R := fun e : ℝ => (∫ r in Ioc (0:ℝ) 1, F r e) - ∑ k ∈ Finset.range (N+1), e^k • c k
    (∃ B : ℝ, 0≤B ∧ ∀ e, |e|≤1 → ‖R e‖ ≤
      B*|e|^(N+1) + (N+2:ℝ)*B*|e|^((d+1)/l)) ∧ R =o[𝓝 0] (fun e : ℝ => |e|^N) := by
  intro c R
  have h (k : ℕ) : ∃ K : ℝ, 0≤K ∧ ∀ r∈Ioc (0:ℝ) 1, ∀ x : ℝ, |x|≤r^l →
      ‖iteratedDeriv k (F r) x‖ ≤ K*r^d := by
    obtain ⟨a,γ,C,ha,hg,hC,h⟩ := cap k
    obtain ⟨D,hD,H⟩ := charge_exponential_power d ha hg
    refine ⟨C*D,by positivity,fun r hr x hx => ?_⟩
    rw [mul_assoc]
    exact (h r hr x hx).trans (mul_le_mul_of_nonneg_left (H r hr) hC)
  choose K hK H using h
  let B := |M| + ∑ k ∈ Finset.range (N+2),K k
  have hsum := Finset.sum_nonneg (s:=Finset.range (N+2)) (fun k _ => hK k)
  have hB : 0≤B := add_nonneg (abs_nonneg _) hsum
  have bound (e : ℝ) (he : |e|≤1) : ‖R e‖ ≤
      B*|e|^(N+1) + (N+2:ℝ)*B*|e|^((d+1)/l) := by
    refine (integrated_charge_split F N hl hd hB he smooth ?_ ?_ (meas e) jets).2.2
    · exact fun r hr => (size r hr e he).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_right hsum)) (Real.rpow_nonneg hr.1.le _))
    · intro r hr k hk x hx
      have hk' : K k ≤ B := (Finset.single_le_sum (f:=K) (fun i _ => hK i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_add_of_nonneg_left (abs_nonneg _))
      exact (H k r hr x hx).trans (mul_le_mul_of_nonneg_right hk' (Real.rpow_nonneg hr.1.le _))
  exact ⟨⟨B,hB,bound⟩,charge_remainder_small N order R bound⟩

end UV.HeatLinkDeterminant
