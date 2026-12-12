import UV.ShellHeatChart

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

/-- The transverse Hessian with the conventional scalar factor absorbed
into P. The contraction is the adjoint of the two-form insertion. -/
def curvature (Q A : V 4) (l k : Fin 4) := Q l*A k-Q k*A l
def hessian (P : ℝ) (Q A : V 4) :=
  P • (WithLp.toLp 2 (fun k => ∑ l, Q l * curvature Q A l k) : V 4)

theorem transverse (P : ℝ) (Q : V 4) (A : SectorPlane.UnitVector (V 4))
    (ha : ⟪Q,A.val⟫ = 0) :
    hessian P Q A.val = (‖Q‖^2 * P) • A.val := by
  have hq : (∑ l, Q l*Q l) = ‖Q‖^2 := by
    simpa only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial] using real_inner_self_eq_norm_sq Q
  have hz : (∑ l, Q l*A.val l) = 0 := by
    simpa only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm] using ha
  ext k
  change P*(∑ l, Q l * curvature Q A.val l k) = ‖Q‖^2 * P * A.val k
  simp only [curvature,mul_sub,Finset.sum_sub_distrib,← mul_assoc]
  rw [← Finset.sum_mul]
  have he : (∑ l, Q l*Q k*A.val l) = Q k*(∑ l, Q l*A.val l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hq,he,hz]
  ring

theorem transverse_port (P : ℝ) {Q : V 4} (hq : Q ≠ 0)
    (A : SectorPlane.UnitVector (V 4)) (ha : ⟪Q,A.val⟫ = 0) :
    ⟪A.val,(‖Q‖^2)⁻¹ • hessian P Q A.val⟫ = P := by
  rw [transverse P Q A ha,smul_smul,inv_mul_cancel_left₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)),
    real_inner_smul_right,real_inner_self_eq_norm_sq,A.property]
  ring

variable (i : Fin n) (j : ℕ) {L : ℝ}
def density (L : ℝ) (p : ℝ × ℝ) (X : ℝ) :=
  p.1⁻¹ * exp (-((1/L)^2)*p.1) * h p.2 * exp (-(p.1*h p.2)*X) *
    marked K i j (p.1*p.2/L^2) (p.1*(1-p.2)/L^2)

def polarization (L X : ℝ) := ∫ p, density K i j L p X ∂times

def joined (L : ℝ) (w : (ℝ × ℝ) × V 4) :=
  (‖w.2‖^2)⁻¹ * (‖w.2‖^2 * density K i j L w.1 (‖w.2‖^2))

theorem density_eq (hL : 0 < L) (p : ℝ × ℝ) (hp : 0 < p.1 ∧ p.2 ∈ Ioo (0:ℝ) 1)
    (X : ℝ) : density K i j L p X = block K i j ((1/L)^2) p X := by
  have ht := hp.1
  have hu := hp.2.1
  have hv := sub_pos.mpr hp.2.2
  unfold density block
  rw [normalized_trace K i j (by positivity) (by positivity),
    show p.1*p.2/L^2 = (1/L)^2*p.1*p.2 by ring,
    show p.1*(1-p.2)/L^2 = (1/L)^2*p.1*(1-p.2) by ring]

theorem threshold (hL : 0 < L) :
    Integrable (joined K i j L) (times.prod volume) ↔ 2+(n:ℝ)/2 < j := by
  rw [← joint_all K i j (by positivity : 0 < (1/L)^2)]
  apply integrable_congr
  have hq : ∀ᵐ Q : V 4, Q ≠ 0 := by simp [ae_iff]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_time,
    Measure.quasiMeasurePreserving_snd.ae hq] with w hw h
  rw [joined,inv_mul_cancel_left₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)),
    density_eq K i j hL w.1 hw]
  rfl

/-- Slicing is included so an undefined Bochner integral cannot
accidentally count as a finite zero polarization. -/
theorem polarization_iff (hL : 0 < L) :
    ((∀ᵐ Q : V 4, Integrable (fun p => density K i j L p (‖Q‖^2)) times) ∧
      Integrable (fun Q : V 4 => polarization K i j L (‖Q‖^2))) ↔ 2+(n:ℝ)/2 < j := by
  have hd : 0 < (1/L)^2 := by positivity
  rw [← joint_all K i j hd,integrable_prod_iff' (sewn_meas K i j _).aestronglyMeasurable]
  apply and_congr
  · apply eventually_congr
    filter_upwards with Q
    exact integrable_congr (ae_time.mono fun p hp => density_eq K i j hL p hp _)
  apply integrable_congr
  filter_upwards with Q
  apply integral_congr_ae
  filter_upwards [ae_time] with p hp
  rw [density_eq K i j hL p hp]
  exact (Real.norm_of_nonneg (block_pos K i j hd hp.1 hp.2 (‖Q‖^2))).symm

end UV.ShellHeat
