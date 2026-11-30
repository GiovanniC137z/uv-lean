import UV.OpticalVolumeShell
import UV.ContinueOrderedTorusGaussian
import UV.Convergence

/-! Whole-lattice upper bounds for the optical hopping along the common normal
coordinate, uniform as the physical three-torus expands. -/

noncomputable section
namespace UV.OpticalPairVolume
open UV.SectorPlane Real Set

private theorem scaled_envelope {κ : ℝ} (hk : 0<κ) (d : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ z : ℝ, 0≤z → z^d*exp (-(κ*z^2)) ≤ D*exp (-(κ/2*z^2)) := by
  let a := κ/2
  have ha : 0<a := half_pos hk
  let D := exp a*(d.factorial:ℝ)/a^d
  have D0 : 0≤D := by dsimp [D]; positivity
  refine ⟨D,D0,?_⟩
  intro z hz
  have e : z≤1+z^2 := by nlinarith [sq_nonneg (z-1)]
  have H := UV.pow_mul_exp_neg_le ha (show 0≤1+z^2 by positivity) d
  calc
    _ ≤ (1+z^2)^d*exp (-(κ*z^2)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz e d) (exp_pos _).le
    _ = exp a*((1+z^2)^d*exp (-(a*(1+z^2))))*exp (-(κ/2*z^2)) := by
      rw [mul_left_comm (exp a),mul_assoc,←exp_add,←exp_add]
      congr 2
      dsimp [a]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left H (exp_pos _).le).trans_eq
      (by dsimp [D]; ring)) (exp_pos _).le

private theorem momentum_scale {L : ℝ} (hL : 0 < L) (n : OrderedHopWinding) :
    ‖orderedTorusMomentum (fun _ => 2*π/L) n‖ =
      L⁻¹*‖orderedTorusMomentum (fun _ => 2*π) n‖ := by
  have eq : orderedTorusMomentum (fun _ => 2*π/L) n =
      L⁻¹ • orderedTorusMomentum (fun _ => 2*π) n := by
    ext j
    change 2*π/L*(n j:ℝ)=L⁻¹*(2*π*(n j:ℝ))
    ring
  rw [eq,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hL).le]

/-- Every momentum, including the harmonic matter slot, enters this sum.
The bound uses precisely one physical spatial volume and d additional powers
of the hard momentum scale K. -/
theorem full_cubic_hop_budget {κ : ℝ} (hκ : 0 < κ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L K : ℝ}, 1 ≤ L → 1 ≤ K →
      let H := fun n : OrderedHopWinding =>
        let p := ‖orderedTorusMomentum (fun _ => 2*π/L) n‖
        p^d * exp (-(κ*(p/K)^2))
      Summable H ∧ (∑' n, H n) ≤ C*L^3*K^(3+d) := by
  obtain ⟨D,hD,henv⟩ := scaled_envelope hκ d
  obtain ⟨B,hB,budget⟩ := ordered_torus_gaussian_shift (δ := fun _ => 2*π)
    (fun _ => by positivity) (a := κ/2) (by positivity)
  refine ⟨D*B,mul_nonneg hD hB,?_⟩
  intro L K hL hK H
  have hL0 := zero_lt_one.trans_le hL
  have hK0 := zero_lt_one.trans_le hK
  let w := ((L*K)⁻¹)^2
  have hw : 0<w := by dsimp [w]; positivity
  have hLK : 1 ≤ L*K := one_le_mul_of_one_le_of_one_le hL hK
  have hw1 : w ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (mul_pos hL0 hK0).le) (inv_le_one_of_one_le₀ hLK)
  have h := budget w hw hw1 0
  simp only [add_zero] at h
  let G (n : OrderedHopWinding) := exp (-(κ/2*w)*‖orderedTorusMomentum (fun _ => 2*π) n‖^2)
  have e (n : OrderedHopWinding) : H n ≤ (K^d*D)*G n := by
    let p := ‖orderedTorusMomentum (fun _ => 2*π/L) n‖
    have hp : 0≤p := norm_nonneg _
    have z := henv (p/K) (div_nonneg hp hK0.le)
    calc
      _ = K^d*((p/K)^d*exp (-(κ*(p/K)^2))) := by
        change p^d*_ = _
        rw [←mul_assoc,←mul_pow,show K*(p/K)=p by field_simp]
      _ ≤ K^d*(D*exp (-(κ/2*(p/K)^2))) := mul_le_mul_of_nonneg_left z (pow_nonneg hK0.le _)
      _ = _ := by
        dsimp [G,p,w]
        rw [momentum_scale hL0, mul_assoc]
        congr 3
        ring
  have gsum : Summable G := h.1
  have hs := gsum.mul_left (K^d*D)
  have sumH := hs.of_nonneg_of_le (fun n => by dsimp [H]; positivity) e
  refine ⟨sumH, (sumH.tsum_le_tsum e hs).trans ?_⟩
  rw [tsum_mul_left]
  have eb : sqrt w = (L*K)⁻¹ := sqrt_sq (inv_pos.mpr (mul_pos hL0 hK0)).le
  have bound : (∑' n, G n) ≤ B*(L*K)^3 := by simpa only [eb,inv_inv] using h.2
  apply (mul_le_mul_of_nonneg_left bound (mul_nonneg (pow_nonneg hK0.le _) hD)).trans_eq
  rw [pow_add]
  ring

/-- The source power s=(3+d)α/2 on the proper interval, with a constant
independent of the cube and the shared depth. -/
theorem radius_hop_sum {κ α : ℝ} (hκ : 0 < κ) (ha : 0 < α) (v : ℝ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r : ℝ}, 1 ≤ L → 0 < r → r ≤ 1 →
      let H := fun n : OrderedHopWinding =>
        opticalHop v κ α d (orderedTorusMomentum (fun _ => 2*π/L) n) r
      Summable H ∧ (∑' n, H n) ≤ C*L^3*r^(-((3+(d:ℝ))*α/2)) := by
  obtain ⟨C,hC,sum⟩ := full_cubic_hop_budget hκ d
  refine ⟨|v| * C, mul_nonneg (abs_nonneg _) hC,?_⟩
  intro L r hL hr hr1 H
  let K := r^(-α/2)
  have hK : 1 ≤ K := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by linarith)
  have he : r^α = (K⁻¹)^2 := by
    dsimp [K]
    rw [← rpow_neg hr.le, ← rpow_mul_natCast hr.le]
    congr 1
    push_cast
    ring
  have q (n : OrderedHopWinding) : H n = |v| * (‖orderedTorusMomentum (fun _ => 2*π/L) n‖^d *
      exp (-(κ*(‖orderedTorusMomentum (fun _ => 2*π/L) n‖/K)^2))) := by
    dsimp [H,opticalHop]
    rw [mul_assoc,he]
    congr 3
    ring
  let F := fun n : OrderedHopWinding => ‖orderedTorusMomentum (fun _ => 2*π/L) n‖^d *
      exp (-(κ*(‖orderedTorusMomentum (fun _ => 2*π/L) n‖/K)^2))
  obtain ⟨hs,hbound⟩ := sum (L := L) (K := K) hL hK
  change Summable F at hs
  change (∑' n, F n) ≤ _ at hbound
  have hf : H = fun n => |v| * F n := funext q
  rw [hf,tsum_mul_left]
  refine ⟨hs.mul_left _, (mul_le_mul_of_nonneg_left hbound (abs_nonneg v)).trans_eq ?_⟩
  have ep : K^(3+d) = r^(-((3+(d:ℝ))*α/2)) := by
    dsimp [K]
    rw [← rpow_mul_natCast hr.le]
    congr 1
    push_cast
    ring
  rw [ep]
  ring

/-- Vacuum coefficient of one actual cubic momentum at the common radius. -/
def modeVacuum (m T v κ α L : ℝ) (d : ℕ) (r : ℝ → ℝ) (n : OrderedHopWinding) :=
  (timeOrderedSlot m (fun s => opticalHop v κ α d
    (orderedTorusMomentum (fun _ => 2*π/L) n) (r s)) T).1

/-- On any continuous path uniformly away from the tip the entire product of
slot factors converges to a positive number. Its logarithm costs at most one
spatial volume. The upper constant is uniform in all such paths. -/
theorem positive_path_product {m T κ α : ℝ} (hm : 0 < m) (hT : 0 ≤ T)
    (hκ : 0 < κ) (ha : 0 < α) (v : ℝ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε L : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ L → ∀ r : ℝ → ℝ,
      ContinuousOn r (Icc 0 T) → (∀ t ∈ Icc 0 T, ε ≤ r t) →
      let X := modeVacuum m T v κ α L d r
      Summable (fun n => log (X n)) ∧ (∀ n, 1 ≤ X n) ∧
      HasProd X (exp (∑' n, log (X n))) ∧
      log (∏' n, X n) ≤ T*C*L^3*ε^(-((3+(d:ℝ))*α/2)) := by
  obtain ⟨C,hC,cost⟩ := radius_hop_sum hκ ha v d
  refine ⟨C,hC,?_⟩
  intro ε L hε hε1 hL r hr hmin X
  let k := orderedTorusMomentum (fun _ => 2*π/L)
  let H := fun n => opticalHop v κ α d (k n) ε
  let b := fun (n : OrderedHopWinding) t => opticalHop v κ α d (k n) (r t)
  have bc (n) : ContinuousOn (b n) (Icc 0 T) := by
    have p := hr.rpow_const (p := α) fun t ht => Or.inl (hε.trans_le (hmin t ht)).ne'
    exact continuousOn_const.mul (continuous_exp.comp_continuousOn ((continuousOn_const.mul p).mul continuousOn_const).neg)
  have hpos (n t) : 0 ≤ b n t := by dsimp [b,opticalHop]; positivity
  have ef : frozenVacuum m 0 T = 1 := by
    have he : slotEnergy m 0 = m := by simp [slotEnergy, sqrt_sq hm.le]
    rw [frozenVacuum,he,div_self hm.ne',one_mul,cosh_add_sinh,←exp_add]
    simp
  have hx (n) : 1 ≤ X n ∧ log (X n) ≤ T*H n := by
    obtain ⟨a,g⟩ := timeOrdered_vacuum_bounds hm hT (B := 0) le_rfl (bc n) (fun t _ => hpos n t)
    rw [ef] at a
    refine ⟨a, g.trans ?_⟩
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT
      ((bc n).intervalIntegrable_of_Icc hT) (intervalIntegrable_const (b := T) (c := H n))
      (fun s hs => by
        change opticalHop v κ α d (k n) (r s) ≤ opticalHop v κ α d (k n) ε
        apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ |v| * ‖k n‖^d)
        apply exp_le_exp.mpr
        have q := rpow_le_rpow hε.le (hmin s hs) ha.le
        exact neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q hκ.le) (sq_nonneg _)))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using h
  obtain ⟨hs,hcost⟩ := cost hL hε hε1
  have hmaj : Summable (fun n => T*H n) := hs.mul_left T
  have hl := hmaj.of_nonneg_of_le (fun n => log_nonneg (hx n).1) (fun n => (hx n).2)
  have prod : HasProd X (exp (∑' n, log (X n))) := by
    convert hl.hasSum.rexp using 1
    funext n
    exact (exp_log (zero_lt_one.trans_le (hx n).1)).symm
  refine ⟨hl, fun n => (hx n).1, prod, ?_⟩
  rw [prod.tprod_eq, log_exp]
  refine (hl.tsum_le_tsum (fun n => (hx n).2) hmaj).trans ?_
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left hcost hT).trans_eq
  ring

/-- For the full ordered mode product on every annular path the lower constant
is independent of the box and the annulus. No infinite product is used before
its convergence has been established. -/
theorem full_annular_vacuum {m T v κ α : ℝ} (hm : 0 < m) (hT : 0 < T) (hv : v ≠ 0)
    (hk : 0 < κ) (ha : 0 < α) (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {L δ : ℝ}, 1 ≤ L → 0 < δ → δ ≤ 1 →
      let K := δ^(-α/2)
      let h := 2*π/L
      2*h ≤ K → ∀ r : ℝ → ℝ, ContinuousOn r (Icc 0 T) →
      (∀ t ∈ Icc 0 T, r t ∈ Icc δ (2*δ)) →
      c*L^3*K^(3+d) ≤ log (∏' n, modeVacuum m T v κ α L d r n) := by
  classical
  obtain ⟨c,hc,gain⟩ := annular_shell_gain hm hT hv hk.le ha d
  obtain ⟨_,_,prod⟩ := positive_path_product hm hT.le hk ha v d
  refine ⟨c,hc,?_⟩
  intro L δ hL hd h1 K h hK r hr hcap
  let X := modeVacuum m T v κ α L d r
  let f := shellMode ⌊K/h⌋₊
  have oneK : 1≤K := one_le_rpow_of_pos_of_le_one_of_nonpos hd h1 (by linarith)
  have low := gain (zero_lt_one.trans_le hL) hd oneK hK r hr hcap
  change _ ≤ log (∏ j, X (f j)) at low
  obtain ⟨hs,hx,hp,_⟩ := prod hd h1 hL r hr (fun t ht => (hcap t ht).1)
  change HasProd X _ at hp
  change _ ≤ log (∏' n, X n)
  rw [hp.tprod_eq, log_exp]
  rw [Real.log_prod Finset.univ _ (fun j _ => (zero_lt_one.trans_le (hx (f j))).ne')] at low
  apply low.trans
  have upper := hs.sum_le_tsum (Finset.univ.map f) (fun n _ => log_nonneg (hx n))
  simpa only [Finset.sum_map] using upper

end UV.OpticalPairVolume
