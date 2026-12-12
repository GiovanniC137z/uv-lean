import UV.HeatLinkDepthCompetition
import UV.HeatLinkSpectralDeficit
import UV.ContinueRelativeSpectralMoment
import UV.HeatLinkGroundBarrier

/-! Intermediate inequalities for the heat link and the relative rest fibre. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology

namespace UV.HeatLinkDeterminant

theorem power_log_upper (b : NormalReciprocalBasis) {m α δ : ℝ}
    (hm : 0<m) (ha : 0<α) (hd : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ r ∈ Ioc (0:ℝ) 1,
      0 ≤ powerLog b m α r ∧ powerLog b m α r ≤ C*r^(-(α*(4+δ)/2)) ∧
      C*r^(-(α*(4+δ)/2)) = C*(r^(α/2))^(-(4+δ)) := by
  let p := α*(4+δ)/2
  have hp : 2*α<p := by dsimp [p]; nlinarith
  obtain ⟨s,hs,lt⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((power_log_subcritical b hm ha hp).eventually_lt_const zero_lt_one)
  let C := max 1 (powerLog b m α s)
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨C,zero_lt_one.trans_le hC,fun r hr => ?_⟩
  have hrp := hr.1
  refine ⟨by unfold powerLog radialVacuumLog; positivity,?_,?_⟩
  · rw [rpow_neg hrp.le,←div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos hrp p),mul_comm]
    rcases le_total r s with h|h
    · exact (show r^p * powerLog b m α r < 1 from lt ⟨hrp,h⟩).le.trans hC
    have hh : powerLog b m α r ≤ powerLog b m α s := by
      unfold powerLog
      rw [radialVacuumLog_eq b hm zero_lt_one (rpow_pos_of_pos hrp α),
        radialVacuumLog_eq b hm zero_lt_one (rpow_pos_of_pos hs α),one_mul,one_mul]
      exact freeLog_antitone b hm (sqrt_pos.mpr (rpow_pos_of_pos hs α))
        (sqrt_le_sqrt (rpow_le_rpow hs.le h ha.le))
    exact (mul_le_of_le_one_left (by unfold powerLog radialVacuumLog; positivity)
      (rpow_le_one hrp.le hr.2 (by dsimp [p]; positivity))).trans (hh.trans (le_max_right ..))
  · rw [←Real.rpow_mul hrp.le]
    ring_nf

theorem matched_scale_fourth {r α : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (ha : α ≤ 2) (lam : ℝ) :
    let s := r^(α/2)
    ((s^2)⁻¹ + r^(2*lam)*((r^2)⁻¹+s*(r^3)⁻¹))^2 ≤
      8*(r^(-2*α)+r^(4*lam+α-6)) := by
  intro s
  have hp := hr.1
  have hs : 0 < s := rpow_pos_of_pos hp _
  have h : r ≤ s := by
    simpa [s] using rpow_le_rpow_of_exponent_ge hp hr.2 (show α/2≤1 by linarith)
  let y := r^(2*lam)*s*(r^3)⁻¹
  have ey : y^2 = r^(4*lam+α-6) := by
    dsimp [y,s]
    rw [mul_pow,mul_pow,inv_pow,←pow_mul,show 3*2=6 by decide,←rpow_mul_natCast hp.le,←rpow_mul_natCast hp.le,←rpow_add hp,←Real.rpow_natCast,←div_eq_mul_inv,←rpow_sub hp]
    ring_nf
  have ex : ((s^2)⁻¹)^2 = r^(-2*α) := by
    rw [inv_pow,←pow_mul,show 2*2=4 by decide]
    dsimp [s]
    rw [←rpow_mul_natCast hp.le,←rpow_neg hp.le]; ring_nf
  have hx : (r^2)⁻¹ ≤ s*(r^3)⁻¹ := by field_simp; exact h
  have ht : r^(2*lam)*((r^2)⁻¹+s*(r^3)⁻¹) ≤ 2*y := by
    dsimp [y]
    nlinarith only [mul_le_mul_of_nonneg_left hx (rpow_pos_of_pos hp (2*lam)).le]
  apply (pow_le_pow_left₀ (by positivity) (add_le_add_left ht ((s^2)⁻¹)) 2).trans
  rw [←ex,←ey]
  nlinarith [sq_nonneg ((s^2)⁻¹-2*y),sq_nonneg ((s^2)⁻¹)]

theorem trace_log_deficit {I : Type*} {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hs : Summable x) :
    ∑' i, log (1+x i) = (∑' i, x i) - ∑' i, deficit (x i) := by
  have h : Summable (fun i => deficit (x i)) := hs.of_nonneg_of_le
    (fun i => (div_nonneg (sq_nonneg _) (by have := hx i; positivity)).trans (deficit_bounds (hx i)).1)
    (fun i => (deficit_bounds (hx i)).2.1)
  rw [←hs.tsum_sub h]
  simp [deficit]

theorem compressed_jensen {I : Type*} (x w : I → ℝ) (hx : ∀ i, 0≤x i) (hw : ∀ i,w i∈Icc 0 1)
    (hs : Summable x) {N : ℝ} (hN : HasSum w N) (hn : 0<N) :
    let a := ∑' i, w i*x i
    a^2/(2*(N+a)) ≤ N*deficit (a/N) ∧ N*deficit (a/N) ≤ ∑' i, deficit (x i) := by
  intro a
  have ha : 0≤a := tsum_nonneg (fun i => mul_nonneg (hw i).1 (hx i))
  let t := a/N
  have ht : 0≤t := div_nonneg ha hn.le
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left (deficit_bounds ht).1 hn.le)
    dsimp [t]
    field_simp; linarith
  have hd := hs.of_nonneg_of_le
    (fun i => (div_nonneg (sq_nonneg _) (by have := hx i; positivity)).trans (deficit_bounds (hx i)).1)
    (fun i => (deficit_bounds (hx i)).2.1)
  let q := t/(1+t)
  have hp (i : I) : q*(w i*x i)+(deficit t-q*t)*w i ≤ deficit (x i) := by
    have h := hx i
    have g := log_le_sub_one_of_pos (show 0<(1+x i)/(1+t) by positivity)
    rw [log_div (by positivity) (by positivity)] at g
    have j : deficit t + q*(x i-t) ≤ deficit (x i) := by
      unfold deficit q
      field_simp at g ⊢
      linarith
    calc
      _ = w i * (deficit t+q*(x i-t)) := by ring
      _ ≤ w i * deficit (x i) := mul_le_mul_of_nonneg_left j (hw i).1
      _ ≤ _ := mul_le_of_le_one_left ((div_nonneg (sq_nonneg _) (by positivity)).trans
        (deficit_bounds h).1) (hw i).2
  have sm := hs.of_nonneg_of_le (fun i => mul_nonneg (hw i).1 (hx i))
    (fun i => mul_le_of_le_one_left (hx i) (hw i).2)
  have g := ((sm.mul_left q).add (hN.summable.mul_left (deficit t-q*t))).tsum_le_tsum hp hd
  rw [Summable.tsum_add (sm.mul_left _) (hN.summable.mul_left _),tsum_mul_left,tsum_mul_left,hN.tsum_eq] at g
  change q*a + (deficit t-q*t)*N ≤ _ at g
  rw [show q*a + (deficit t-q*t)*N = N*deficit t by dsimp [t]; field_simp; ring] at g
  exact g

end UV.HeatLinkDeterminant

namespace UV.ContinueRelativeSpectralMoment
open private weight_limit from UV.ContinueRelativeSpectralMoment

theorem second_signal {μ : Measure ℝ} {ω : ℕ → ℝ} {ℓ : ℝ}
    (hω : ∀ n, 0 < ω n) (htop : Tendsto ω atTop atTop)
    (hi : ∀ n, Integrable (kernel (ω n)) μ)
    (herr : Tendsto (fun n ↦ (((ω n)^3 : ℝ) : ℂ) *
      (coefficient μ (ω n) - kernel (ω n) ℓ)) atTop (𝓝 0)) :
    (∀ n, (ω n)^2*(1+ω n*(coefficient μ (ω n)).im) =
      ∫ E, (ω n)^2*E^2/((ω n)^2+E^2) ∂μ) ∧
    Tendsto (fun n => ∫ E, (ω n)^2*E^2/((ω n)^2+E^2) ∂μ) atTop (𝓝 (ℓ^2)) := by
  rw [measure_eq_dirac_of_resolvent_error hω htop hi herr]
  simp only [coefficient,integral_dirac,kernel_im]
  constructor
  · intro n
    have := hω n
    field_simp
    ring
  · have h := (weight_limit hω htop ℓ).mul_const (ℓ^2)
    rw [one_mul] at h
    exact h.congr fun n => by unfold weight; ring

end UV.ContinueRelativeSpectralMoment

namespace UV.SectorPlane

theorem chord_laplace_b_positive {t : ℝ} (ht : 0 ≤ t) :
    0 < 24*(2-3*t+2*t^2)/(2+t)^5 := by
  have : 0 < 2-3*t+2*t^2 := by nlinarith [sq_nonneg (4*t-3)]
  positivity

end UV.SectorPlane
