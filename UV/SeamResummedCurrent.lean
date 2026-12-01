import UV.NeutralTipChargeTail
/-! A heavy-tailed signed current can interfere constructively or
destructively. Negligible simultaneous large currents suffice for the
exact fixed-hop tail coefficient. -/
noncomputable section
namespace UV.SeamResummed
open Real MeasureTheory Set Filter Finset
open scoped Topology
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] (μ : Measure Ω) [IsFiniteMeasure μ]

def aboveNorm (X : Ω→E) (t : ℝ) := {ω | t<‖X ω‖}

private theorem scale {T : ℝ→ℝ} {a c : ℝ} {p : ℕ} (hc : 0<c)
    (h : Tendsto (fun t : ℝ => t^p*T t) atTop (𝓝 a)) :
    Tendsto (fun t : ℝ => t^p*T (c*t)) atTop (𝓝 (a/c^p)) := by
  apply ((h.comp (tendsto_id.const_mul_atTop hc)).div_const (c^p)).congr
  intro t
  dsimp
  rw [mul_pow]; field_simp

private theorem two_current_tails {p : ℕ} {f g : Ω→E} {a b : ℝ}
    (mg : Measurable (fun ω => ‖g ω‖))
    (fL : Tendsto (fun t : ℝ => t^p*μ.real (aboveNorm f t)) atTop (𝓝 a))
    (gL : Tendsto (fun t : ℝ => t^p*μ.real (aboveNorm g t)) atTop (𝓝 b))
    (joint : Tendsto (fun t : ℝ => t^p*μ.real (aboveNorm f t ∩ aboveNorm g t)) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => t^p*μ.real (aboveNorm (fun ω => f ω+g ω) t)) atTop (𝓝 (a+b)) := by
  let U := fun t => aboveNorm f t ∪ aboveNorm g t
  let B := fun t => aboveNorm f t ∩ aboveNorm g t
  let H := aboveNorm (fun ω => f ω+g ω)
  have unionL : Tendsto (fun t : ℝ => t^p*μ.real (U t)) atTop (𝓝 (a+b)) := by
    apply (show Tendsto _ atTop (𝓝 (a+b)) from by simpa using (fL.add gL).sub joint).congr
    intro t
    have id := measureReal_union_add_inter (μ:=μ) (s:=aboveNorm f t)
      (show MeasurableSet (aboveNorm g t) from measurableSet_lt measurable_const mg)
    dsimp [U]
    rw [←add_sub_cancel_right (μ.real (aboveNorm f t ∪ aboveNorm g t)) (μ.real (aboveNorm f t ∩ aboveNorm g t)),id]
    ring
  have limits (c : ℝ) (hc : 0<c) (δ : ℝ) (hd : 0<δ) :
      Tendsto (fun t : ℝ => t^p*μ.real (U (c*t)) - t^p*μ.real (B (δ*t))) atTop (𝓝 ((a+b)/c^p)) ∧
      Tendsto (fun t : ℝ => t^p*μ.real (U (c*t)) + t^p*μ.real (B (δ*t))) atTop (𝓝 ((a+b)/c^p)) :=
    ⟨by simpa using (scale hc unionL).sub (scale hd joint),by simpa using (scale hc unionL).add (scale hd joint)⟩
  have cont : ContinuousAt (fun c : ℝ => (a+b)/c^p) 1 := continuousAt_const.div (continuousAt_id.pow _) (by simp)
  have lim : Tendsto (fun c : ℝ => (a+b)/c^p) (𝓝 1) (𝓝 (a+b)) := by simpa using cont.tendsto
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have h := (lim.eventually (lt_mem_nhds hl)).filter_mono (nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Ioi 1))
    obtain ⟨c,hc,hgt⟩ := (h.and self_mem_nhdsWithin).exists
    have hg : 1<c := hgt
    filter_upwards [((limits c (by linarith) (c-1) (by linarith)).1.eventually (lt_mem_nhds hc)),eventually_gt_atTop (0:ℝ)] with t ht pos
    apply ht.trans_le
    have Hsub : U (c*t) ⊆ H t ∪ B ((c-1)*t) := by
      intro ω hω
      change c*t<‖f ω‖ ∨ c*t<‖g ω‖ at hω
      change t<‖f ω+g ω‖ ∨ ((c-1)*t<‖f ω‖ ∧ (c-1)*t<‖g ω‖)
      by_cases hh : t<‖f ω+g ω‖
      · exact Or.inl hh
      right
      obtain lf|lg := hω
      · constructor
        · linarith
        · linarith [norm_le_add_norm_add (f ω) (g ω)]
      · constructor
        · linarith [norm_le_add_norm_add' (f ω) (g ω)]
        · linarith
    have I := (measureReal_mono (μ:=μ) Hsub).trans (measureReal_union_le ..)
    rw [←mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg pos.le p)
  · intro l hl
    have h := (lim.eventually (gt_mem_nhds hl)).and (lt_mem_nhds (show (0:ℝ)<1 by norm_num))
    have h' := h.filter_mono (nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Iio 1))
    obtain ⟨c,⟨hc,pos⟩,hc1⟩ := (h'.and self_mem_nhdsWithin).exists
    have lt1 : c<1 := hc1
    filter_upwards [((limits c pos (1-c) (by linarith)).2.eventually (gt_mem_nhds hc)),eventually_gt_atTop (0:ℝ)] with t ht tp
    apply lt_of_le_of_lt _ ht
    have Hsub : H t ⊆ U (c*t) ∪ B ((1-c)*t) := by
      intro ω hω
      change t<‖f ω+g ω‖ at hω
      change (c*t<‖f ω‖ ∨ c*t<‖g ω‖) ∨ ((1-c)*t<‖f ω‖ ∧ (1-c)*t<‖g ω‖)
      by_cases h : c*t<‖f ω‖ ∨ c*t<‖g ω‖
      · exact Or.inl h
      push_neg at h
      right
      constructor <;> linarith [h.1,h.2,norm_add_le (f ω) (g ω)]
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left ((measureReal_mono (μ:=μ) Hsub).trans (measureReal_union_le ..)) (pow_nonneg tp.le p)

open Classical in
/-- The current norm in any finite family has one leading tail from each
hop, including in the presence of arbitrary relative orientations. There
is no independence assumption on the vector-valued currents. -/
theorem finite_current_tail {J : Type*} (s : Finset J) (X : J→Ω→E) (D : J→ℝ) (p : ℕ)
    (mx : ∀ i,Measurable (fun ω => ‖X i ω‖))
    (one : ∀ i,Tendsto (fun t : ℝ => t^p*μ.real (aboveNorm (X i) t)) atTop (𝓝 (D i)))
    (pairs : ∀ i j,i≠j → Tendsto (fun t : ℝ => t^p*μ.real (aboveNorm (X i) t ∩ aboveNorm (X j) t)) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => t^p*μ.real {ω | t<‖∑ i∈s,X i ω‖}) atTop (𝓝 (∑ i∈s,D i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp [show ¬t<0 by linarith]
  | @insert j s hj ih =>
    let f := fun ω => ∑ i∈s,X i ω
    have joint : Tendsto (fun t : ℝ => t^p*μ.real (aboveNorm f t ∩ aboveNorm (X j) t)) atTop (𝓝 0) := by
      let c := ((s.card+1:ℕ):ℝ)⁻¹
      have cpos : 0<c := by dsimp [c]; positivity
      have cle : c≤1 := by dsimp [c]; rw [inv_le_one₀ (by positivity)]; exact_mod_cast Nat.le_add_left 1 s.card
      have ij (i) (hi : i∈s) := scale cpos (pairs i j (ne_of_mem_of_not_mem hi hj))
      have sumL := tendsto_finset_sum s fun i hi => ij i hi
      simp only [zero_div,sum_const_zero] at sumL
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sumL
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using mul_nonneg (pow_nonneg ht.le _) measureReal_nonneg
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le _)
      apply le_trans _ (measureReal_biUnion_finset_le s (fun i => aboveNorm (X i) (c*t) ∩ aboveNorm (X j) (c*t)))
      refine measureReal_mono ?_
      intro ω hω
      obtain ⟨big,jn⟩ := hω
      have ex : ∃ i∈s,c*t<‖X i ω‖ := by
        by_contra! notex
        have bound := (norm_sum_le s (fun i => X i ω)).trans (s.sum_le_sum (fun i hi => notex i hi))
        rw [sum_const,nsmul_eq_mul] at bound
        have eq : (((s.card:ℝ)+1)*c)=1 := by dsimp [c];push_cast; field_simp
        change t<‖∑ i∈s,X i ω‖ at big
        nlinarith [show (0:ℝ)<c*t from mul_pos cpos ht,congrArg (·*t) eq]
      obtain ⟨i,hi,hh⟩ := ex
      exact Set.mem_iUnion_of_mem i (Set.mem_iUnion_of_mem hi ⟨hh,lt_of_le_of_lt (mul_le_of_le_one_left ht.le cle) jn⟩)
    have prev : Tendsto (fun t : ℝ => t^p*μ.real (aboveNorm f t)) atTop (𝓝 (∑ i∈s,D i)) := ih
    have z := two_current_tails μ (mx j) prev (one j) joint
    simpa only [aboveNorm,sum_insert hj,f,add_comm] using z
end UV.SeamResummed
