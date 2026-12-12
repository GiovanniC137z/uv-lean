import UV.ShellHeatFloor

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

def vol (n : ℕ) := volume.real (ball (0:V n) 1)
theorem vol_pos (n : ℕ) : 0 < vol n :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_ne_top

theorem ball_vol (h : 0 < T) (a : ℝ) (ha : 0 < a) (x : V n)
    (hs : ball x (a*√T) ⊆ B n) :
    (μ n).real (ball x (a*√T)) = a^n * T^(N n) * vol n := by
  rw [measureReal_def,μ,Measure.restrict_apply measurableSet_ball,inter_eq_left.mpr hs,
    Measure.addHaar_ball_of_pos volume _ (by positivity),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace_fin,mul_pow,N,
    Real.rpow_div_two_eq_sqrt _ h.le,Real.rpow_natCast]
  rfl

theorem mass_vol (n : ℕ) : (μ n).real univ = vol n := by
  simp [measureReal_def,μ,B,Measure.addHaar_closedBall volume _ zero_le_one,vol]

def floorC (n : ℕ) := exp (-1) / massG n
theorem floor_pos (n : ℕ) : 0 < floorC n := by unfold floorC massG; positivity

theorem Neumann.near (hx : x ∈ B n) (hy : y ∈ B n) (ht : 0 < T)
    (hd : ‖x-y‖ ≤ 2*√T) : floorC n * T^(-N n) ≤ K.p T x y := by
  rw [floorC,div_mul_eq_mul_div,div_le_iff₀ (by unfold massG; positivity),mul_comm]
  refine le_trans ?_ (K.free_lower hx hy ht)
  unfold G
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (x-y),sq_sqrt ht.le]

theorem Neumann.row {s : ℝ} (hs : 0 < s) (x : V n) : Integrable (K.p s x) (μ n) :=
  int ((K.spatial hs).comp (continuous_const.prodMk continuous_id))

theorem Neumann.col {s : ℝ} (hs : 0 < s) (y : V n) :
    Integrable (fun z => K.p s z y) (μ n) :=
  int ((K.spatial hs).comp (continuous_id.prodMk continuous_const))

theorem Neumann.mass_col {s : ℝ} (hs : 0 < s) (hy : y ∈ B n) :
    (∫ z, K.p s z y ∂μ n) = 1 := by
  rw [← K.mass s hs y hy]
  exact integral_congr_ae ((aeB n).mono fun z hz => K.sym _ hs z hz y hy)

theorem Neumann.floor_piece (hx : x ∈ B n) (ht : 0 < T) (ht' : T ≤ 1) :
    ∃ f : V n → ℝ, Integrable f (μ n) ∧
      (∀ z, 0 ≤ f z ∧ f z ≤ K.p T x z ∧ f z ≤ floorC n*T^(-N n)) ∧
      (∫ z, f z ∂μ n) = floorC n*vol n := by
  let c := (1-√T) • x
  have ht1 : √T ≤ 1 := by simpa using Real.sqrt_le_sqrt ht'
  have hc : ‖c‖ ≤ 1-√T := by
    unfold c
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr ht1) (memB.mp hx)
  have hs : ball c (1*√T) ⊆ B n := by
    intro z hz
    rw [memB]
    rw [mem_ball,dist_eq_norm] at hz
    linarith [norm_le_norm_sub_add z c]
  let C := floorC n*T^(-N n)
  have hp : 0 ≤ C := mul_nonneg (floor_pos n).le (by positivity)
  refine ⟨(ball c (1*√T)).indicator (fun _ => C),
    (integrable_const _).indicator measurableSet_ball,?_,?_⟩
  · intro z
    by_cases hz : z ∈ ball c (1*√T)
    · rw [indicator_of_mem hz]
      refine ⟨hp,K.near hx (hs hz) ht ?_,le_rfl⟩
      have hz' := mem_ball.mp hz
      have he : x-c = √T • x := by unfold c; rw [sub_smul,one_smul,sub_sub_cancel]
      have hf : dist x c ≤ √T := by
        rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
        exact mul_le_of_le_one_right (sqrt_nonneg _) (memB.mp hx)
      rw [←dist_eq_norm]
      linarith [dist_triangle x c z,dist_comm c z]
    · rw [indicator_of_notMem hz]
      exact ⟨le_rfl,K.pos _ ht _ _,hp⟩
  · rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,ball_vol ht _ one_pos c hs,one_pow,
      one_mul,show C = floorC n*T^(-N n) from rfl,Real.rpow_neg ht.le]
    field_simp

def gain (n : ℕ) := min (floorC n*vol n) (1/2)
theorem gain_pos (n : ℕ) : 0 < gain n :=
  lt_min (mul_pos (floor_pos n) (vol_pos n)) (by norm_num)

theorem Neumann.step (hx : x ∈ B n) (hy : y ∈ B n) {s r M : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1) (hr : 0 < r) (hM : 0 ≤ M) (hm : ∀ z ∈ B n, K.p r z y ≤ M) :
    K.p (s+r) x y ≤ floorC n * s^(-N n) + (1-gain n)*M := by
  obtain ⟨f,hf,hb,he⟩ := K.floor_piece hx hs hs'
  let C := floorC n * s^(-N n)
  rw [K.semigroup _ hs _ hr x hx y hy]
  have hprod : Integrable (fun z => K.p s x z * K.p r z y) (μ n) :=
    int (((K.spatial hs).comp (continuous_const.prodMk continuous_id)).mul
      ((K.spatial hr).comp (continuous_id.prodMk continuous_const)))
  have hi := (K.col hr y).const_mul C
  have hj := ((K.row hs x).sub hf).mul_const M
  refine (integral_mono_ae hprod (hi.add hj) ?_).trans ?_
  · filter_upwards [aeB n] with z hz
    obtain ⟨_,h₁,h₂⟩ := hb z
    change K.p s x z * K.p r z y ≤ C*K.p r z y + (K.p s x z - f z)*M
    unfold C
    nlinarith [mul_le_mul_of_nonneg_right h₂ (K.pos r hr z y),
      mul_le_mul_of_nonneg_left (hm z hz) (sub_nonneg.mpr h₁),
      show C= floorC n*s^(-N n) from rfl]
  · rw [integral_add' hi hj,integral_const_mul,integral_mul_const,integral_sub' (K.row hs x) hf,
      he,K.mass_col hr hy,K.mass _ hs x hx,mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) hM)

end UV.ShellHeat
