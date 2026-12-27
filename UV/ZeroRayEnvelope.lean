import UV.ZeroRayLattice

/-! A single inverse moment envelope for the direct two-mark contact and
the separated pair, uniform over all four growing-box Fourier modes. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open UV.FurtherCurvatureShell
open scoped Matrix.Norms.L2Operator Topology
namespace UV.RelativeSoft

open private radius_cost from UV.RelativeChordGraphs

set_option maxHeartbeats 900000

theorem width_cost {κ α C : ℝ} {N : ℕ} (hκ : 0 < κ) (hα : 0 < α) (hC : 0 ≤ C)
    (hN : 4 * α ≤ (N : ℝ)) (n : ℕ) (r : Depth) :
    C * softDepthWidth κ α r ^ n * ((min (softDepthWidth κ α r) 1) ^ 6)⁻¹ ≤
      C * (sqrt κ) ^ n * (((min (sqrt κ) 1) ^ 4)⁻¹) ^ 2 * ((r : ℝ)⁻¹) ^ N := by
  have hr := r.property.1
  have hr1 := r.property.2.le
  let σ := softDepthWidth κ α r
  have hs : 0 < σ := sqrt_pos.mpr (softDepthWidthSq_pos hκ r)
  have hmin : 0 < min σ 1 := lt_min hs zero_lt_one
  have hi : ((min σ 1) ^ 6)⁻¹ ≤ (((min σ 1) ^ 4)⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_of_le_one hmin.le (min_le_right ..) (by decide))
  have hw := radius_cost hκ hα hr hr1 hC 2 0 n
  simp only [pow_zero, mul_one, Nat.cast_ofNat, Nat.cast_zero, mul_zero, add_zero] at hw
  have hpow : (r : ℝ) ^ (-(2 * α * 2)) ≤ ((r : ℝ)⁻¹) ^ N := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  exact (mul_le_mul_of_nonneg_left hi (mul_nonneg hC (pow_nonneg hs.le n))).trans
    (hw.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))

/-- One vertex pays for the entire charged trace momentum. All transfer
dependence remains explicit, including at coincident marks. -/
theorem block_packet {κ α m : ℝ} {N : ℕ} (hκ : 0 < κ) (hα : 0 < α)
    (hm : 0 < m) (hN : 4 * α ≤ (N : ℝ)) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : Vertex n) (r : Depth) (k : OSFourSpace),
      ‖v.blockAtWidths m 0 (softDepthWidth κ α r) k‖ ≤
        B * v.transferSize ^ 6 * ((r : ℝ)⁻¹) ^ N * normalPacketWeight k := by
  obtain ⟨K,hK,H⟩ := charged_contact_moment_all_widths n 6
  refine ⟨m⁻¹ * (K * (sqrt κ) ^ n * (((min (sqrt κ) 1) ^ 4)⁻¹) ^ 2), by positivity, ?_⟩
  intro v r k
  let σ := softDepthWidth κ α r
  have hs : 0 < σ := sqrt_pos.mpr (softDepthWidthSq_pos hκ r)
  have cost := (H v σ hs k).trans
    (mul_le_mul_of_nonneg_right (width_cost hκ hα hK hN n r) (by positivity))
  let B := K * (sqrt κ) ^ n * (((min (sqrt κ) 1) ^ 4)⁻¹) ^ 2
  have loc : ‖v.contact σ k‖ ≤ (B * ((r : ℝ)⁻¹) ^ N * v.transferSize ^ 6) *
      normalPacketWeight k := by
    rw [normalPacketWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact cost
  exact (norm_mul_le ..).trans ((mul_le_mul (propagator_norm hm 0 _) loc
    (norm_nonneg _) (inv_pos.mpr hm).le).trans_eq (by unfold B; ring))

theorem single_uniform {m : ℝ} (hm : 0 < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : Vertex 0) (σ : ℝ), 0 < σ → ∀ k,
      ‖v.blockAtWidths m 0 σ k‖ ≤ B := by
  obtain ⟨K,hK,H⟩ := marked_decay 0 0
  refine ⟨m⁻¹ * K, by positivity, ?_⟩
  intro v σ hs k
  have hc : ‖v.contact σ k‖ ≤ K := by
    let f := fun t => mark σ v.directions (k + chordShift v.incoming v.transfers t)
    have h : ∀ᵐ t ∂twoBandPathFractions 1, ‖f t‖ ≤ K :=
      ae_of_all _ fun t => by simpa [f] using H σ hs v.directions (k + chordShift v.incoming v.transfers t)
    change ‖∫ t, f t ∂twoBandPathFractions 1‖ ≤ K
    simpa using norm_integral_le_of_norm_le_const h
  exact (norm_mul_le ..).trans (mul_le_mul (propagator_norm hm 0 _) hc
    (norm_nonneg _) (inv_pos.mpr hm).le)

theorem full_polarization_packet {κ α m : ℝ} {N : ℕ} (hκ : 0 < κ) (hα : 0 < α)
    (hm : 0 < m) (hN : 4 * α ≤ (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ConeUnitDirection) (r : Depth) (p k : OSFourSpace),
      ‖relativePolarization m (softDepthWidth κ α r) 1 u p k‖ ≤
      C * ((r : ℝ)⁻¹) ^ N * (1 + ‖p‖) ^ 6 * normalPacketWeight k := by
  obtain ⟨A,hA,a⟩ := block_packet hκ hα hm hN 0
  obtain ⟨B,hB,b⟩ := single_uniform hm
  obtain ⟨D,hD,d⟩ := block_packet hκ hα hm hN 1
  refine ⟨4 * (D * 2 ^ 6 + A * B), by positivity, ?_⟩
  intro u r p k
  let v := transferVertex u 0 (fun _ : Fin 1 => 1) p
  let w := transferVertex u 1 (fun _ : Fin 1 => -1) p
  let t := transferVertex u 0 ![1,-1] p
  have hv : v.transferSize ≤ 1 + ‖p‖ := by
    simp [v, transferVertex, Vertex.transferSize]
  have ht : t.transferSize ≤ 2 * (1 + ‖p‖) := by
    simp [t, transferVertex, Vertex.transferSize, Fin.sum_univ_two]
    linarith
  have hr := r.property.1
  have hs : 0 < softDepthWidth κ α r := sqrt_pos.mpr (softDepthWidthSq_pos hκ r)
  have hn : 0 ≤ normalPacketWeight k := by unfold normalPacketWeight; positivity
  have lim {n : ℕ} (q : Vertex n) {L Z : ℝ} (hZ : 0 ≤ Z) (hL : q.transferSize ≤ L) :
      Z * q.transferSize ^ 6 * ((r : ℝ)⁻¹) ^ N * normalPacketWeight k ≤
      Z * L ^ 6 * ((r : ℝ)⁻¹) ^ N * normalPacketWeight k := by
    have : 0 ≤ q.transferSize := by unfold Vertex.transferSize; positivity
    gcongr
  have av := (a v r k).trans (lim v hA hv)
  have dt := (d t r k).trans (lim t hD ht)
  have prod := (norm_mul_le ..).trans
    (mul_le_mul av (b w _ hs k) (norm_nonneg _) (by positivity))
  have tr (M : DiracMatrix) {z : ℝ} (hh : ‖M‖ ≤ z) :=
    (wilson_trace_le_opnorm M).trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
  rw [relativePolarization, one_pow, one_mul, Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  exact (norm_sub_le ..).trans ((add_le_add (tr _ dt) (tr _ prod)).trans_eq (by ring))

theorem polarization_packet {κ α m : ℝ} {N : ℕ} (hκ : 0 < κ) (hα : 0 < α)
    (hm : 0 < m) (hN : 4 * α ≤ (N : ℝ)) (u : ConeUnitDirection) (b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Depth) (p k : OSFourSpace), ‖p‖ ≤ b →
      ‖relativePolarization m (softDepthWidth κ α r) 1 u p k‖ ≤
      C * ((r : ℝ)⁻¹) ^ N * normalPacketWeight k := by
  obtain ⟨C,hC,H⟩ := full_polarization_packet hκ hα hm hN
  refine ⟨C * (1 + b) ^ 6, by positivity, ?_⟩
  intro r p k hp
  have hr := r.property.1
  have hw : 0 ≤ normalPacketWeight k := by unfold normalPacketWeight; positivity
  apply (H u r p k).trans
  calc
    _ ≤ C * ((r : ℝ)⁻¹) ^ N * (1 + b) ^ 6 * normalPacketWeight k := by gcongr
    _ = _ := by ring

theorem rayBox_bound {κ α m : ℝ} {N : ℕ} (hκ : 0 < κ) (hα : 0 < α)
    (hm : 0 < m) (hN : 4 * α ≤ (N : ℝ)) (z b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ (r : Depth) (t : ℝ), |t| ≤ b →
      |rayBox κ α m z R r t| ≤ C * ((r : ℝ)⁻¹) ^ N := by
  obtain ⟨A,hA,H⟩ := polarization_packet hκ hα hm hN softTransverse b hb
  obtain ⟨B,hB,L⟩ := packet_per_volume
  refine ⟨z ^ 2 * (A * B), by positivity, ?_⟩
  intro R hR r t ht
  let p := heatSectorCoordinates (softRayMomentum t)
  have hp : ‖p‖ ≤ b := by simpa only [p, LinearIsometryEquiv.norm_map, softRayMomentum_norm] using ht
  have hr := r.property.1
  have hR' := zero_lt_one.trans_le hR
  have hd := inv_pos.mpr hR'
  obtain ⟨hS,hvol⟩ := L R⁻¹ hd (inv_le_one_of_one_le₀ hR)
  have hs : 0 < softDepthWidth κ α r := sqrt_pos.mpr (softDepthWidthSq_pos hκ r)
  have hsum := (relative_chord_polarization_integrable hd hm hs 1 softTransverse p).2
  have hbd := hsum.tsum_le_tsum (fun k => H r p (boxMomentum R⁻¹ k) hp)
    (hS.mul_left (A * ((r : ℝ)⁻¹) ^ N))
  rw [tsum_mul_left] at hbd
  let f := fun k => relativePolarization m (softDepthWidth κ α r) 1 softTransverse p
    (boxMomentum R⁻¹ k)
  have hed : exp (-(2 * (r : ℝ) * ‖p‖)) ≤ 1 := exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
  have hnorm : |∑' k, f k| ≤ _ := (show |∑' k, f k| ≤ ∑' k, ‖f k‖ by
    rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hsum).trans hbd
  have hq := div_le_div_of_nonneg_right hnorm (by positivity : 0 ≤ (2 * π / R⁻¹) ^ 4)
  rw [mul_div_assoc (A * ((r : ℝ)⁻¹) ^ N) (∑' k, normalPacketWeight (boxMomentum R⁻¹ k))] at hq
  have hfinal := hq.trans (mul_le_mul_of_nonneg_left hvol (by positivity : 0 ≤ A * ((r : ℝ)⁻¹) ^ N))
  change |z ^ 2 * (exp (-(2 * (r : ℝ) * ‖p‖)) * ((∑' k, f k) / (2 * π / R⁻¹) ^ 4))| ≤ _
  rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos (exp_pos _),
    abs_of_pos (by positivity : 0 < (2 * π / R⁻¹) ^ 4)]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (by positivity : 0 ≤ |∑' k, f k| / (2 * π / R⁻¹) ^ 4) hed).trans hfinal) (sq_nonneg z)).trans_eq (by ring)

end UV.RelativeSoft
