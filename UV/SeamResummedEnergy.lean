import UV.SeamResummedCurrent

/-! Covariance half-energies of finite chord-current sums in the neutral slab. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory Set Filter Finset Real
open scoped Topology

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

def halfEnergy (X : Ω → E) (ω : Ω) : ℝ := ‖X ω‖ ^ 2 / 2

omit [MeasurableSpace Ω] in
private theorem energy_event (X : Ω → E) {t : ℝ} (ht : 0 ≤ t) :
    {ω | t ^ 2 / 2 < halfEnergy X ω} = aboveNorm X t := by
  ext ω
  change t ^ 2 / 2 < ‖X ω‖ ^ 2 / 2 ↔ t < ‖X ω‖
  rw [div_lt_div_iff_of_pos_right zero_lt_two, sq_lt_sq₀ ht (norm_nonneg _)]

private theorem scale_to_norm {S : ℝ → ℝ} {D : ℝ}
    (h : Tendsto (fun x : ℝ => x ^ 10 * S x) atTop (𝓝 D)) :
    Tendsto (fun t : ℝ => t ^ 20 * S (t ^ 2 / 2)) atTop (𝓝 ((2:ℝ)^10 * D)) := by
  have H := (h.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (zero_lt_two : (0:ℝ)<2))).const_mul ((2:ℝ)^10)
  exact H.congr fun t => by dsimp; ring

/-- At each set of distinct fixed hop times the half-energy of the whole
signed current has the sum of the individual tenth-tail constants.
Only pairwise simultaneous large energies need to be negligible. -/
theorem finite_energy_tail (μ : Measure Ω) [IsFiniteMeasure μ] {J : Type*}
    (s : Finset J) (X : J → Ω → E) (D : J → ℝ)
    (mx : ∀ i, Measurable (fun ω => ‖X i ω‖))
    (one : ∀ i, Tendsto (fun t : ℝ => t^10 * μ.real {ω | t < halfEnergy (X i) ω}) atTop (𝓝 (D i)))
    (pairs : ∀ i j, i ≠ j → Tendsto (fun t : ℝ => t^10 * μ.real
      ({ω | t < halfEnergy (X i) ω} ∩ {ω | t < halfEnergy (X j) ω})) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => t^10 * μ.real {ω | t < halfEnergy (fun ω => ∑ i∈s, X i ω) ω})
      atTop (𝓝 (∑ i∈s, D i)) := by
  have a (i) := (scale_to_norm (one i)).congr' (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [energy_event _ ht])
  have b (i j) (ij : i ≠ j) := (scale_to_norm (pairs i j ij)).congr' (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [energy_event _ ht, energy_event _ ht])
  have H := finite_current_tail μ s X (fun i => (2:ℝ)^10 * D i) 20 mx a
    (fun i j ij => by simpa using b i j ij)
  have infinity : Tendsto (fun t : ℝ => sqrt (2*t)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k^2+1)] with t ht
    apply le_sqrt_of_sq_le
    nlinarith [sq_nonneg k]
  have L := (H.comp infinity).div_const ((2:ℝ)^10)
  rw [←Finset.mul_sum, mul_div_cancel_left₀ _ (by norm_num)] at L
  apply L.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have sq := sq_sqrt (show 0 ≤ 2*t by positivity)
  let Y := fun ω => ∑ i∈s, X i ω
  have eq : {ω | sqrt (2*t) < ‖Y ω‖} = {ω | t < halfEnergy Y ω} := by
    change aboveNorm Y (sqrt (2*t)) = _
    rw [←energy_event Y (sqrt_nonneg (2*t)), sq, mul_div_cancel_left₀ _ (by norm_num)]
  change (sqrt (2*t)^20 * μ.real {ω | sqrt (2*t) < ‖Y ω‖}) / 2^10 = _
  rw [eq, show sqrt (2*t)^20 = (2*t)^10 by rw [←sq,←pow_mul]; norm_num]
  dsimp [Y]
  ring

/-- A correlated nonnegative Gauss term with finite eleventh moment preserves
the fixed-time asymptotic of the Maxwell half-energy. -/
theorem finite_energy_add_coulomb_tail (μ : Measure Ω) [IsFiniteMeasure μ] {J : Type*}
    (s : Finset J) (X : J → Ω → E) (D : J → ℝ)
    (mx : ∀ i, Measurable (fun ω => ‖X i ω‖))
    (one : ∀ i, Tendsto (fun t : ℝ => t^10 * μ.real {ω | t < halfEnergy (X i) ω}) atTop (𝓝 (D i)))
    (pairs : ∀ i j, i ≠ j → Tendsto (fun t : ℝ => t^10 * μ.real
      ({ω | t < halfEnergy (X i) ω} ∩ {ω | t < halfEnergy (X j) ω})) atTop (𝓝 0))
    (B : Ω → ℝ) (hB : ∀ ω, 0 ≤ B ω) (hi : Integrable (fun ω => B ω^(11:ℝ)) μ) :
    Tendsto (fun t : ℝ => t^10 * μ.real {ω | t < halfEnergy (fun ω => ∑ i∈s, X i ω) ω + B ω})
      atTop (𝓝 (∑ i∈s, D i)) :=
  UV.NeutralTipCharge.tenth_tail_add_coulomb μ _ B hB (by norm_num) hi (finite_energy_tail μ s X D mx one pairs)


/-- A common one-chord tail bound gives the h²¹ majorant for a current with
h hops, independently of the relative directions and hop times. -/
theorem finite_energy_budget (μ : Measure Ω) [IsFiniteMeasure μ] {J : Type*}
    (s : Finset J) (hs : s.Nonempty) (X : J → Ω → E) (C : ℝ)
    (budget : ∀ i ∈ s, ∀ v : ℝ, 0 < v →
      v^10 * μ.real {ω | v < halfEnergy (X i) ω} ≤ C) {t : ℝ} (ht : 0 < t) :
    t^10 * μ.real {ω | t < halfEnergy (fun ω => ∑ i∈s, X i ω) ω} ≤ C * (s.card:ℝ)^21 := by
  let h := (s.card:ℝ)
  have hp : 0 < h := by dsimp [h]; exact_mod_cast Finset.card_pos.mpr hs
  let v := t / h^2
  have vp : 0 < v := div_pos ht (sq_pos_of_pos hp)
  have id : h^2 * v = t := by dsimp [v]; field_simp
  have incl : {ω | t < halfEnergy (fun ω => ∑ i∈s, X i ω) ω} ⊆
      ⋃ i∈s, {ω | v < halfEnergy (X i) ω} := by
    intro ω hω
    by_contra! absent
    simp only [mem_iUnion, mem_setOf_eq, not_exists, not_lt] at absent
    have each (i) (hi : i∈s) : ‖X i ω‖ ≤ sqrt (2*v) :=
      le_sqrt_of_sq_le (by have ll := absent i hi; dsimp [halfEnergy] at ll; linarith)
    have bound := (norm_sum_le s (fun i => X i ω)).trans (s.sum_le_sum each)
    rw [sum_const,nsmul_eq_mul] at bound
    have square := sq_le_sq₀ (norm_nonneg _) (mul_nonneg hp.le (sqrt_nonneg _)) |>.mpr bound
    rw [mul_pow, sq_sqrt (show 0≤2*v by positivity)] at square
    change t < ‖∑ i∈s, X i ω‖ ^ 2 / 2 at hω
    nlinarith
  have scaled (i) (hi : i ∈ s) : t^10 * μ.real {ω | v < halfEnergy (X i) ω} ≤ h^20 * C := by
    have H := mul_le_mul_of_nonneg_left (budget i hi v vp) (pow_nonneg hp.le 20)
    calc
      _ = h^20 * (v^10 * μ.real {ω | v < halfEnergy (X i) ω}) := by
        conv_lhs => rw [←id]
        ring
      _ ≤ _ := H
  calc
    _ ≤ t^10 * ∑ i∈s, μ.real {ω | v < halfEnergy (X i) ω} :=
      mul_le_mul_of_nonneg_left ((measureReal_mono incl).trans (measureReal_biUnion_finset_le ..)) (pow_nonneg ht.le 10)
    _ = _ := Finset.mul_sum ..
    _ ≤ ∑ _i∈s, h^20 * C := s.sum_le_sum scaled
    _ = _ := by rw [sum_const, nsmul_eq_mul]; dsimp [h]; ring

/-- A uniform conditional eleventh Coulomb moment and the Maxwell budget
bound all fixed-hop cost tails by the same polynomial in h. -/
theorem finite_energy_add_coulomb_budget (μ : Measure Ω) [IsFiniteMeasure μ]
    {h : ℕ} (hh : 0 < h) (A B : Ω → ℝ) {C M : ℝ}
    (maxwell : ∀ v : ℝ, 0 < v → v^10 * μ.real {ω | v < A ω} ≤ C * (h:ℝ)^21)
    (nn : ∀ ω, 0 ≤ B ω) (intB : Integrable (fun ω => B ω^11) μ) (moment : (∫ ω, B ω^11 ∂μ) ≤ M)
    {t : ℝ} (ht : 1 ≤ t) :
    t^10 * μ.real {ω | t < A ω + B ω} ≤ (2^10*C + 2^11*M) * (h:ℝ)^21 := by
  let v := t/2
  have vp : 0 < v := by dsimp [v]; linarith
  have H := maxwell v vp
  have bm := mul_meas_ge_le_integral_of_nonneg (μ:=μ)
    (Eventually.of_forall fun ω => pow_nonneg (nn ω) 11) intB (v^11)
  have bi : {ω | v < B ω} ⊆ {ω | v^11 ≤ B ω^11} :=
    fun ω b => pow_le_pow_left₀ vp.le (le_of_lt b) 11
  have bnd := (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) bi) (pow_nonneg vp.le 11)).trans (bm.trans moment)
  have incl : {ω | t < A ω+B ω} ⊆ {ω | v < A ω} ∪ {ω | v < B ω} := by
    intro ω hg
    change v < A ω ∨ v < B ω
    change t < A ω + B ω at hg
    dsimp [v]; by_contra! no; linarith [no.1,no.2]
  have hb : t^10 * μ.real {ω | v < B ω} ≤ 2^11 * M := by
    apply le_trans _ (mul_le_mul_of_nonneg_left bnd (by positivity : 0 ≤ (2:ℝ)^11))
    have eq : (2:ℝ)^11 * v^11 = t^11 := by dsimp [v]; ring
    rw [←mul_assoc,eq,pow_succ]
    have nn2 : 0 ≤ t^10*μ.real {ω | v < B ω} := mul_nonneg (by positivity) measureReal_nonneg
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) nn2]
  have ha : t^10 * μ.real {ω | v < A ω} ≤ 2^10 * (C*(h:ℝ)^21) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (2:ℝ)^10))
    dsimp [v]; ring_nf; exact le_rfl
  have m0 : 0 ≤ M := (mul_nonneg (pow_nonneg vp.le 11) measureReal_nonneg).trans bnd
  have hl : (1:ℝ) ≤ (h:ℝ)^21 := one_le_pow₀ (by exact_mod_cast hh)
  calc
    _ ≤ t^10*(μ.real {ω | v < A ω} + μ.real {ω | v < B ω}) :=
      mul_le_mul_of_nonneg_left ((measureReal_mono incl).trans (measureReal_union_le ..)) (by positivity)
    _ ≤ 2^10*(C*(h:ℝ)^21) + 2^11*M := by rw [mul_add]; exact add_le_add ha hb
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hl m0]

end UV.SeamResummed
