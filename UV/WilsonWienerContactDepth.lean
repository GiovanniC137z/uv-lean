import UV.WilsonWienerContactZero
import UV.WilsonPowerDepth
import UV.WilsonChargeReturn

/-! Exact shared-depth criterion for the spin-traced, fully sewn, single
oriented contact at g=1 with transverse external transfers. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset MeasureTheory UV.SectorPlane
open scoped ENNReal

private theorem slice_le_entry (H : ℝ) (j : Fin 4) (k : OrderedHopWinding) :
    wilsonSliceWeight H k ≤ photonEntry (wilsonVisitedMatrix H) j j (j.insertNth (0:ℤ) k) := by
  let p := (j.insertNth (0:ℤ) k : Frequency)
  have eq : wilsonVisitAxisWeight H j p = wilsonPhotonAxisWeight (wilsonVisitedMatrix H) p j := by
    simp only [wilsonVisitAxisWeight,wilsonPhotonAxisWeight,wilsonVisitedMatrix,Complex.ofReal_re]
  rw [←wilson_visit_perpendicular H j k,eq]
  change wilsonPhotonAxisWeight (wilsonVisitedMatrix H) p j ≤ photonEntry (wilsonVisitedMatrix H) j j p
  by_cases z : p=0
  · simp only [wilsonPhotonAxisWeight,photonEntry,if_pos z,le_refl]
  have atj : p j=0 := Fin.insertNth_apply_same _ _ _
  simp only [wilsonPhotonAxisWeight,photonEntry,if_neg z,atj,Int.cast_zero,zero_pow (by decide : 2≠0),
    add_zero,div_one]
  exact ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)

theorem sewn_contact_slice_lower {m w : ℝ} (hm : 0<m) (hw : 0<w)
    (ρ : Fin 4 → ℝ → ℝ) (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j))
    (supp : ∀ j, Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (nonneg : ∀ j t,0≤ρ j t) (somePos : ∀ j,∃ t,0<ρ j t)
    (j : Fin 4) (s : Bool) {a : ℕ} (external : Fin a → Frequency)
    (perp : ∀ t, external t j=0) (n : ℕ) :
    ∃ c : ℝ≥0∞, 0<c ∧ c<⊤ ∧ ∀ H, c*(wilsonSliceBudget H)^n ≤ sewnContact m w ρ j s external n H := by
  let N := a+(n+n)
  let coeff := constantSpinFactor m w s N*(contactLengthMoment m w ρ j N:ℂ)
  let c := ENNReal.ofReal ‖coeff‖
  have sn : (wilsonHopSign s:ℂ)≠0 := by cases s <;> simp [wilsonHopSign]
  have nz : coeff≠0 := by
    apply mul_ne_zero _ (Complex.ofReal_ne_zero.mpr (positive_contact_moment hm hw.le ρ sm supp nonneg somePos j N).ne')
    dsimp only [constantSpinFactor]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
      (pow_ne_zero _ sn)) (inv_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne'))) (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hw.ne'))
  refine ⟨c,ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr nz),ENNReal.ofReal_lt_top,?_⟩
  intro H
  let embed := fun (k : Fin n → OrderedHopWinding) (i : Fin n) => (j.insertNth (0:ℤ) (k i) : Frequency)
  have inj : Function.Injective embed := by
    intro k t eq
    funext i v
    simpa only [embed,Fin.insertNth_apply_succAbove] using congrFun (congrFun eq i) (j.succAbove v)
  have axial (k : Fin n → OrderedHopWinding) (b : Fin N) : contactTransfers external (embed k) b j=0 := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) b
    · simp only [contactTransfers,Fin.append_left,perp]
    · refine Fin.addCases (fun u => ?_) (fun u => ?_) i
      · simp only [contactTransfers,Fin.append_left,Fin.append_right,embed,Fin.insertNth_apply_same]
      · simp only [contactTransfers,Fin.append_right,Pi.neg_apply,embed,Fin.insertNth_apply_same,neg_zero]
  unfold sewnContact
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective inj _)
  rw [wilsonSliceBudget,←wilson_joint_visit_sum,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [mul_comm c]
  apply mul_le_mul'
  · exact prod_le_prod' (fun i _ => slice_le_entry H j (k i))
  · apply le_trans _ (ENNReal.le_tsum (0:Frequency) (f:=fun u => ENNReal.ofReal ‖contactAmplitude m w ρ j s (contactTransfers external (embed k)) u‖))
    rw [constant_transverse_amplitude hm hw.le ρ j s _ (axial k)]

/-- The criterion over an arbitrary finite positive depth measure includes its
zero-depth atom. The four physical smooth preparation densities are nonnegative
and each is nonzero somewhere. Opposite nonzero transverse external probes are
included, as are all axial-zero external transfer lists. -/
theorem sewn_contact_depth_iff {m w : ℝ} (hm : 0<m) (hw : 0<w)
    (ρ : Fin 4 → ℝ → ℝ) (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j))
    (supp : ∀ j, Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (nonneg : ∀ j t,0≤ρ j t) (somePos : ∀ j,∃ t,0<ρ j t)
    (j : Fin 4) (s : Bool) {a : ℕ} (external : Fin a → Frequency)
    (perp : ∀ t, external t j=0) {n : ℕ} (hn : 0<n) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∫⁻ H in Ici (0:ℝ), sewnContact m w ρ j s external n H ∂μ)<⊤ ↔
      μ {0}=0 ∧ (∫⁻ H in Ioc (0:ℝ) 1, ENNReal.ofReal (H^(-(n:ℝ)/2)) ∂μ)<⊤ := by
  obtain ⟨c,cpos,cfin,low⟩ := sewn_contact_slice_lower hm hw ρ sm supp nonneg somePos j s external perp n
  obtain ⟨M,mfin,top⟩ := sewn_contact_budget hm hw.le ρ sm supp j s external n
  constructor
  · intro h
    apply (wilson_slice_depth_iff μ hn).mp
    simp_rw [wilson_joint_visit_sum]
    have fin := (lintegral_mono (μ:=μ.restrict (Ici 0)) low).trans_lt h
    rw [lintegral_const_mul' _ _ cfin.ne] at fin
    rcases ENNReal.mul_lt_top_iff.mp fin with both|zero|zero
    · exact both.2
    · exact (cpos.ne' zero).elim
    · change (∫⁻ H in Ici (0:ℝ), (wilsonSliceBudget H)^n ∂μ)<⊤
      rw [zero]; exact ENNReal.zero_lt_top
  · intro h
    have b := (wilson_budget_depth_iff μ hn).mpr h
    have fin : M*8^n<⊤ := ENNReal.mul_lt_top mfin (by finiteness)
    apply lt_of_le_of_lt (b:=(M*8^n)*(∫⁻ H in Ici (0:ℝ), (wilsonVisitBudget H)^n ∂μ))
    · rw [←lintegral_const_mul' _ _ fin.ne]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with H hH
      simpa only [wilson_visited_matrix_budget,mul_pow,mul_assoc] using top H hH
    · exact ENNReal.mul_lt_top fin b

/-- For a common depth with density β H^(β−1) on (0,1], every transverse
contact with n≥1 paired photons passes exactly when n/2 < β. -/
theorem sewn_contact_power_iff {m w β : ℝ} (hm : 0<m) (hw : 0<w) (hβ : 0<β)
    (ρ : Fin 4 → ℝ → ℝ) (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j))
    (supp : ∀ j, Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (nonneg : ∀ j t,0≤ρ j t) (somePos : ∀ j,∃ t,0<ρ j t)
    (j : Fin 4) (s : Bool) {a : ℕ} (external : Fin a → Frequency)
    (perp : ∀ t, external t j=0) {n : ℕ} (hn : 0<n) :
    (∫⁻ H in Ici (0:ℝ), sewnContact m w ρ j s external n H ∂wilsonPowerDepth β)<⊤ ↔ (n:ℝ)/2<β := by
  letI := wilson_power_depth_probability hβ
  exact (sewn_contact_depth_iff hm hw ρ sm supp nonneg somePos j s external perp hn _).trans
    ((wilson_budget_depth_iff _ hn).symm.trans (wilson_power_depth_budget hβ hn))

/-- Positive-depth graph summability for the probability law of the original
marked return, after dividing out the common zero-field partition. -/
theorem normalized_contact_finite {m w d : ℝ} (hm : 0<m) (hw : 0≤w) (hd : 0<d)
    (ρ : Fin 4 → ℝ → ℝ) (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j)) (supp : ∀ j, Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (nonneg : ∀ j t,0≤ρ j t) (somePos : ∀ j,∃ t,0<ρ j t)
    (j : Fin 4) (s : Bool) {a : ℕ} (external : Fin a → Frequency) (n : ℕ) :
    let Z := contactLengthMoment m w ρ j 0
    0<Z ∧ (ENNReal.ofReal Z)⁻¹*(∫⁻ H in Ioi (0:ℝ), sewnContact m w ρ j s external n H
      ∂(WilsonCharge.normalizedReturn d).map Subtype.val)<⊤ := by
  intro Z
  have hz : 0<Z := positive_contact_moment hm hw ρ sm supp nonneg somePos j 0
  refine ⟨hz,ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hz)) ?_⟩
  rw [WilsonCharge.normalized_return_projection,Measure.restrict_smul,lintegral_smul_measure]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (WilsonCharge.return_mass_exact hd).2.1)
    (sewn_contact_finite hm hw hd ρ sm supp j s external n)

end UV.WilsonWiener
