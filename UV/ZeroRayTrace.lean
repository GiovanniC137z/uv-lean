import UV.ZeroRayMark
import UV.ZeroRayLeg

/-! Apply the derivative estimates to the two separated Wilson marks and
to the contact in the physical two-point spin trace. The readout is
extended smoothly only along the positive ray, before sampling. -/

noncomputable section
open MeasureTheory Real Set UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks UV.RelativeSoft
open scoped Matrix.Norms.L2Operator
namespace UV.RayDifference

set_option maxHeartbeats 1000000

def axis := lockedUnit softLongitudinal

def pathSpeed {n : ℕ} (c : ℝ) (a : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  c + ∑ i, x i * a i

theorem speed_bound {n : ℕ} (c : ℝ) (a : Fin n → ℝ) :
    ∀ᵐ x ∂twoBandPathFractions n, |pathSpeed c a x| ≤ 1 + |c| + ∑ i, |a i| := by
  have hall : ∀ᵐ x ∂twoBandPathFractions n, ∀ i, x i ∈ Icc (0 : ℝ) 1 := by
    apply ae_all_iff.mpr
    intro i
    exact Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hall] with x hx
  apply (abs_add_le ..).trans
  apply add_le_add (le_add_of_nonneg_left zero_le_one)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (hx i).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hx i).2

def rayBlock {n : ℕ} (c : ℝ) (a : Fin (n+1) → ℝ) (m σ : ℝ)
    (k : OSFourSpace) (t : ℝ) :=
  (transferVertex softTransverse c a (t • axis.val)).blockAtWidths m 0 σ k

theorem rayBlock_eq {n : ℕ} (c : ℝ) (a : Fin (n+1) → ℝ) (m σ : ℝ)
    (k : OSFourSpace) (t : ℝ) :
    rayBlock c a m σ k t =
      leg m k (c • axis.val) t * averaged (twoBandPathFractions (n+1)) σ
        (fun _ : Fin (n+1) => lockedUnit softTransverse) axis k (pathSpeed c a) (fun _ => 1) t := by
  have he (x : Fin (n+1) → ℝ) : chordShift (c • t • axis.val) (fun i => a i • t • axis.val) x =
      (pathSpeed c a x * t) • axis.val := by
    simp only [chordShift, pathSpeed, add_mul, Finset.sum_mul, add_smul,
      Finset.sum_smul, mul_smul]
  simp only [rayBlock, transferVertex, Vertex.blockAtWidths, Vertex.contact,
    contactAverage, he, averaged, slice, one_smul, leg, smul_comm t c]

theorem rayBlock_good {κ α m : ℝ} {N n : ℕ} (hκ : 0 < κ) (hα : 0 < α)
    (hm : 0 < m) (hN : 4 * α ≤ (N : ℝ)) (j : ℕ) (c : ℝ) (a : Fin (n+1) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Depth) (k : OSFourSpace),
      Good j (rayBlock c a m (softDepthWidth κ α r) k)
        (C * ((r : ℝ)⁻¹) ^ N * normalPacketWeight k) := by
  let L := 1 + |c| + ∑ i, |a i|
  have hL : 0 ≤ L := by unfold L; positivity
  have h1 : 1 ≤ L := (le_add_of_nonneg_right (abs_nonneg c)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  obtain ⟨A,hA,ha⟩ := leg_good hm j (c • axis.val)
  obtain ⟨B,hB,hb⟩ := averaged_good (twoBandPathFractions (n+1)) hκ hα hN j n hL
  refine ⟨2 ^ j * A * B, by positivity, fun r k => ?_⟩
  have hp : Measurable (pathSpeed c a) := by unfold pathSpeed; fun_prop
  have hw : ∀ᵐ _ ∂twoBandPathFractions (n+1), |(1 : ℝ)| ≤ L :=
    ae_of_all _ fun _ => by simpa only [abs_one] using h1
  have h := hb (fun _ => lockedUnit softTransverse) axis r k (pathSpeed c a) (fun _ => 1)
    hp measurable_const (speed_bound c a) hw
  rw [show rayBlock c a m (softDepthWidth κ α r) k = _ from funext
    (rayBlock_eq c a m (softDepthWidth κ α r) k)]
  exact relax (mul (ha k) h) (by exact le_of_eq (by ring))

def reTrace : DiracMatrix →L[ℝ] ℝ :=
  Complex.reCLM.comp ((Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ)

def signedTrace (m σ : ℝ) (k : OSFourSpace) (t : ℝ) :=
  relativePolarization m σ 1 softTransverse (t • axis.val) k

theorem signedTrace_good {κ α m : ℝ} {N : ℕ} (hκ : 0 < κ) (hα : 0 < α)
    (hm : 0 < m) (hN : 4 * α ≤ (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Depth) (k : OSFourSpace),
      Good 3 (signedTrace m (softDepthWidth κ α r) k)
        (C * ((r : ℝ)⁻¹) ^ (N + N) * normalPacketWeight k) := by
  obtain ⟨A,hA,a⟩ := rayBlock_good hκ hα hm hN 3 0 (fun _ : Fin 1 => 1)
  obtain ⟨B,hB,b⟩ := rayBlock_good hκ hα hm hN 3 1 (fun _ : Fin 1 => -1)
  obtain ⟨D,hD,d⟩ := rayBlock_good hκ hα hm hN 3 0 ![1,-1]
  refine ⟨‖reTrace‖ * (D + 2 ^ 3 * A * B), by positivity, fun r k => ?_⟩
  have h := post (sub (d r k) (mul (a r k) (b r k))) reTrace
  have htr (X Y : DiracMatrix) : reTrace (X - Y) = (X.trace - Y.trace).re := by
    change (X - Y).trace.re = _
    rw [Matrix.trace_sub]
  simp only [htr] at h
  unfold signedTrace relativePolarization
  simp only [one_pow, one_mul]
  apply relax h
  have hr := r.property.1
  have hq : 1 ≤ ((r : ℝ)⁻¹) ^ N := one_le_pow₀ (one_le_inv₀ hr |>.mpr r.property.2.le)
  have hp : 0 ≤ normalPacketWeight k := by unfold normalPacketWeight; positivity
  have hw : normalPacketWeight k ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  let Q := ((r : ℝ)⁻¹) ^ N
  let W := normalPacketWeight k
  have hq' : 0 ≤ Q := zero_le_one.trans hq
  have hu : D * Q * W ≤ D * (Q * Q) * W := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hq' hq) hD) hp
  have hv : W * W ≤ W := mul_le_of_le_one_right hp hw
  rw [pow_add]
  calc
    _ = ‖reTrace‖ * (D * Q * W + 2 ^ 3 * A * B * (Q * Q) * (W * W)) := by
      dsimp only [Q,W]
      ring
    _ ≤ ‖reTrace‖ * (D * (Q * Q) * W + 2 ^ 3 * A * B * (Q * Q) * W) :=
      mul_le_mul_of_nonneg_left (add_le_add hu
        (mul_le_mul_of_nonneg_left hv (by positivity))) (norm_nonneg reTrace)
    _ = _ := by dsimp only [Q,W]; ring

def radialTrace (m σ r : ℝ) (k : OSFourSpace) (t : ℝ) :=
  exp (-(2 * r * t)) * signedTrace m σ k t

theorem radialTrace_good {κ α m : ℝ} {N : ℕ} (hκ : 0 < κ) (hα : 0 < α)
    (hm : 0 < m) (hN : 4 * α ≤ (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Depth) (k : OSFourSpace),
      Good 3 (radialTrace m (softDepthWidth κ α r) r k)
        (C * ((r : ℝ)⁻¹) ^ (N + N) * normalPacketWeight k) := by
  obtain ⟨A,hA,h⟩ := signedTrace_good hκ hα hm hN
  refine ⟨2 ^ 3 * (2 ^ 3 * exp 2) * A, by positivity, fun r k => ?_⟩
  exact relax (mul (readout_good 3 r.property.1 r.property.2.le) (h r k))
    (le_of_eq (by ring))

end UV.RayDifference
