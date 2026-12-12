import UV.ShellHeatMark
import UV.ContinuationSectorPlane
noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} (K : Neumann n) (i : Fin n) {s u : ℝ} {x z : V n}

def axis : SectorPlane.UnitVector (V n) :=
  ⟨EuclideanSpace.single i (1:ℝ),by simp⟩
def center (s : ℝ) (x : V n) := x+(√s/2) • (axis i).val

theorem interior_geometry (hs : s ∈ Ioc (0:ℝ) 1) (hx : ‖x‖ ≤ 1/4)
    (hz : z ∈ ball (center i s x) (1/4*√s)) :
    z ∈ B n ∧ ‖x-z‖ ≤ √s ∧ √s/4 ≤ z i - x i ∧ z i - x i ≤ 1 := by
  have ha : ‖(axis i).val‖ = 1 := (axis i).property
  have hc : dist x (center i s x) = √s/2 := by
    rw [dist_comm,dist_eq_norm,center,add_sub_cancel_left,norm_smul,ha,mul_one,
      Real.norm_of_nonneg (by positivity)]
  have ht : √s ≤ 1 := by simpa using sqrt_le_sqrt hs.2
  have he := mem_ball.mp hz
  have hd : dist x z ≤ √s := by
    linarith [dist_triangle x (center i s x) z,dist_comm z (center i s x),sqrt_nonneg s]
  have hu : z ∈ B n := by
    rw [memB,←dist_zero_right]
    linarith [dist_triangle z x 0,dist_triangle x (center i s x) z,dist_comm z x,
      dist_zero_right x,dist_comm z (center i s x)]
  have ho : |z i - center i s x i| ≤ ‖z-center i s x‖ := PiLp.norm_apply_le (z-center i s x) i
  rw [dist_eq_norm] at he hd
  have hc' : center i s x i = x i+√s/2 := by simp [center,axis]
  rw [hc'] at ho
  exact ⟨hu,hd,by linarith [(abs_le.mp ho).1],by linarith [(abs_le.mp ho).2]⟩

theorem mark_lower (j : ℕ) (hs : 0 < s) (hl : √s/4 ≤ z i-x i) (hu : z i-x i ≤ 1) :
    (1/(4*π))^(2*j)*s^j ≤ mark i j x z := by
  have hp : 0 ≤ (z i-x i)/2 := by linarith [sqrt_nonneg s]
  have hb := Real.mul_le_sin hp (by linarith [one_le_pi_div_two])
  have hc : 1/(4*π)*√s ≤ sin ((z i-x i)/2) := by
    refine le_trans ?_ hb
    field_simp
    linarith
  have hv := pow_le_pow_left₀ (by positivity) hc (2*j)
  rw [mul_pow, pow_mul (√s),sq_sqrt hs.le] at hv
  exact hv

theorem ball_lower {f : V n → ℝ} (hi : Integrable f (μ n)) (h₀ : ∀ x, 0 ≤ f x)
    (hs : 0<s) (w : V n) (c : ℝ)
    (hb : ∀ z ∈ ball w (1/4*√s), z ∈ B n ∧ c ≤ f z) :
    (1/4:ℝ)^n*s^(N n)*vol n*c ≤ ∫ z, f z ∂μ n := by
  rw [← ball_vol hs (1/4) (by norm_num) w (fun z hz => (hb z hz).1),
    ← smul_eq_mul,← setIntegral_const,← integral_indicator measurableSet_ball]
  apply integral_mono ((integrable_const _).indicator measurableSet_ball) hi
  intro z
  by_cases hz : z ∈ ball w (1/4*√s)
  · rw [indicator_of_mem hz]
    exact (hb _ hz).2
  rw [indicator_of_notMem hz]
  exact h₀ _

theorem kernel_at_scale (hs : s ∈ Ioc (0:ℝ) 1) (hu : u ∈ Icc (1/3:ℝ) 1)
    (hx : x ∈ B n) (hz : z ∈ B n) (hd : ‖x-z‖ ≤ √s) :
    floorC n*s^(-N n) ≤ K.p (s*u) x z := by
  have hp : 0 < u := by linarith [hu.1]
  have ht := mul_pos hs.1 hp
  have he : √s ≤ 2*√(s*u) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hs.1.le,sq_sqrt ht.le]
    nlinarith [hs.1,hu.1]
  refine le_trans ?_ (K.near hx hz ht (hd.trans he))
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_nonpos ht
    (mul_le_of_le_one_right hs.1.le hu.2) (neg_nonpos.mpr (N_nonneg _))) (floor_pos _).le

theorem M_lower (j : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ u ∈ Icc (1/3:ℝ) (2/3),
      c*s^(-N n)*s^j ≤ M K i j (s*u) (s*(1-u)) := by
  have hp := floor_pos n
  have hv := vol_pos n
  let w := (1/4:ℝ)^n*vol n
  let d := (1/(4*π))^(2*j)
  have hw : 0 < w := by unfold w; positivity
  have hd : 0 < d := by unfold d; positivity
  refine ⟨w*(w*(floorC n)^2*d),by positivity,?_⟩
  intro s hs u hu
  have h₁ := mul_pos hs.1 (by linarith [hu.1] : 0 < u)
  have h₂ := mul_pos hs.1 (by linarith [hu.2] : 0 < 1-u)
  let A := floorC n*s^(-N n)
  have ha := hs.1
  have hb : 0 ≤ A := by unfold A; positivity
  have bound (x : V n) (hx : ‖x‖ ≤ 1/4) :
      (1/4:ℝ)^n*s^(N n)*vol n*(A*A*(d*s^j)) ≤ rowMark K i j (s*u) (s*(1-u)) x := by
    refine ball_lower (int_mark K i h₁ h₂ j x) (fun _ => mark_pos K i h₁ h₂) ha
      (center i s x) _ ?_
    intro z hz
    obtain ⟨hz',hn,hl,hu'⟩ := interior_geometry i hs hx hz
    have hx' : x ∈ B n := memB.mpr (by linarith)
    exact ⟨hz',mul_le_mul (mul_le_mul
      (kernel_at_scale K hs ⟨hu.1,by linarith [hu.2]⟩ hx' hz' hn)
      (kernel_at_scale K hs ⟨by linarith [hu.2],by linarith [hu.1]⟩ hx' hz' hn)
      hb (K.pos _ h₁ _ _)) (mark_lower i j ha hl hu') (by positivity)
      (mul_nonneg (K.pos _ h₁ _ _) (K.pos _ h₂ _ _))⟩
  refine le_trans (le_of_eq ?_) (ball_lower (row_int K i j h₁ h₂)
    (fun _ => row_pos K i h₁ h₂) zero_lt_one 0
    ((1/4:ℝ)^n*s^(N n)*vol n*(A*A*(d*s^j))) ?_)
  · unfold A w
    rw [one_rpow,rpow_neg ha.le]
    field_simp
  · intro x hx
    rw [sqrt_one,mul_one,mem_ball_zero_iff] at hx
    exact ⟨memB.mpr (by linarith), bound x hx.le⟩

end UV.ShellHeat
