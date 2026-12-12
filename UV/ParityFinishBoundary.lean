import UV.ParityFinishMeasurable

/-! Actual two-sided matrix branches over the sector-plane cut. The
boundary representative below is a limsup to avoid choosing pointwise
values at exceptional spectral points. At every boundary value it reduces
to the ordinary limit. -/
noncomputable section
open Set Matrix MeasureTheory Filter Real
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish
variable {n : ℕ}

/-- Only interior continuity (weaker than analyticity), reflection and
the strict matrix sign are used in the phase bound. -/
structure Covariance (n : ℕ) where
  G : ℂ → Mat n
  upper : ContinuousOn G {z | 0 < z.im}
  sign : ∀ z, 0 < z.im → Negative (G z)
  reflect : ∀ z, 0 < z.im → G (conj z) = (G z)ᴴ

def rootReal (v y : ℝ) := √((√(v^2+y^2)+v)/2)

theorem root_pos (v : ℝ) {y : ℝ} (hy : 0 < y) : 0 < rootReal v y := by
  have he : |v| < √(v^2+y^2) := by
    simpa only [sqrt_sq_eq_abs] using sqrt_lt_sqrt (sq_nonneg v)
      (lt_add_of_pos_right (v^2) (sq_pos_of_pos hy))
  exact sqrt_pos.mpr (by linarith [neg_le_abs v])

/-- z = −i√(−v + iy), in the fourth quadrant. -/
def root (v y : ℝ) : ℂ := ⟨rootReal v y,-rootReal (-v) y⟩

theorem root_quadrant (v : ℝ) {y : ℝ} (hy : 0 < y) :
    0 < (root v y).re ∧ (root v y).im < 0 :=
  ⟨root_pos v hy,neg_lt_zero.mpr (root_pos (-v) hy)⟩

theorem root_square (v : ℝ) {y : ℝ} (hy : 0 < y) :
    -(root v y ^ 2) = (-v:ℂ)+(y:ℂ)*Complex.I := by
  have ha : rootReal v y ^2 = (√(v^2+y^2)+v)/2 :=
    sq_sqrt (le_of_lt (sqrt_pos.mp (root_pos _ hy)))
  have hb : rootReal (-v) y ^2 = (√(v^2+y^2)-v)/2 := by
    simpa only [rootReal,neg_sq,sub_eq_add_neg] using sq_sqrt
      (le_of_lt (sqrt_pos.mp (root_pos (-v) hy)))
  have hc : 2 * (rootReal v y * rootReal (-v) y) = y := by
    apply (sq_eq_sq₀ (by unfold rootReal; positivity : 0 ≤ 2 * (rootReal v y * rootReal (-v) y)) hy.le).mp
    rw [mul_pow,mul_pow,ha,hb]
    nlinarith [sq_sqrt (by positivity : 0 ≤ v^2+y^2)]
  apply Complex.ext <;> simp [pow_two,root] <;> nlinarith

theorem root_continuous (y : ℝ) : Continuous (fun v => root v y) := by
  have he (v) : root v y = (rootReal v y:ℂ) - (rootReal (-v) y:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [root]
  simp_rw [he]
  unfold rootReal
  fun_prop

namespace Covariance
variable (G : Covariance n)

def psi (v y : ℝ) : ℂ := (traceLog (G.G (root v y)) + traceLog (G.G (-root v y)))/2

def interior (v y : ℝ) := -2*(G.psi v y).im / π

theorem signs (v : ℝ) {y : ℝ} (hy : 0 < y) :
    Positive (G.G (root v y)) ∧ Negative (G.G (-root v y)) := by
  have ht := neg_pos.mpr (root_quadrant v hy).2
  have he := G.reflect (conj (root v y)) ht
  rw [starRingEnd_self_apply] at he
  exact ⟨he.symm ▸ adjoint_positive _ (G.sign _ ht),G.sign _ ht⟩

theorem interior_bound (v : ℝ) {y : ℝ} (hy : 0 < y) :
    |G.interior v y| ≤ n := by
  obtain ⟨ha,hb⟩ := G.signs v hy
  have he : -2*(G.psi v y).im =
      -((traceLog (G.G (root v y))).im + (traceLog (G.G (-root v y))).im) := by
    simp [psi]
    ring
  rw [interior,he,abs_div,abs_neg,abs_of_pos pi_pos]
  exact (div_le_iff₀ pi_pos).mpr (trace_pair_bound ha hb)

theorem interior_measurable {y : ℝ} (hy : 0 < y) :
    Measurable (fun v => G.interior v y) := by
  have hc := root_continuous y
  have h₁ : Continuous (fun v => G.G (root v y)) := by
    have h : Continuous (fun v => G.G (conj (root v y))) :=
      G.upper.comp_continuous (Complex.continuous_conj.comp hc)
        (fun v => neg_pos.mpr (root_quadrant v hy).2)
    have he (v) : G.G (root v y) = (G.G (conj (root v y)))ᴴ := by
      simpa using G.reflect (conj (root v y)) (neg_pos.mpr (root_quadrant v hy).2)
    simp_rw [he]
    exact h.matrix_conjTranspose
  have h₂ : Continuous (fun v => G.G (-root v y)) :=
    G.upper.comp_continuous hc.neg (fun v => neg_pos.mpr (root_quadrant v hy).2)
  have ha := trace_measurable _ h₁ (fun v => Or.inr (G.signs v hy).1)
  have hb := trace_measurable _ h₂ (fun v => Or.inl (G.signs v hy).2)
  simp [interior,psi]
  fun_prop

def phase (v : ℝ) := limsup (fun j : ℕ => G.interior v (1/(j+1:ℝ))) atTop

theorem measurable : Measurable G.phase :=
  Measurable.limsup (f:=fun j v => G.interior v (1/(j+1:ℝ))) (fun _ => G.interior_measurable
    (by positivity))

theorem bound (v : ℝ) : |G.phase v| ≤ n := by
  have h (j : ℕ) := abs_le.mp (G.interior_bound v (by positivity : 0 < 1/(j+1:ℝ)))
  have h₁ := Eventually.of_forall (f:=atTop) (fun j => (h j).1)
  have h₂ := Eventually.of_forall (f:=atTop) (fun j => (h j).2)
  exact abs_le.mpr ⟨le_limsup_of_frequently_le h₁.frequently (isBoundedUnder_of_eventually_le h₂),
    limsup_le_of_le (isCoboundedUnder_le_of_le _ fun j => (h j).1) h₂⟩

theorem phase_at {v b : ℝ} (h : Tendsto (G.interior v) (𝓝[>] 0) (𝓝 b)) :
    G.phase v = b := by
  have hp : Tendsto (fun j : ℕ => 1/(j+1:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall (fun j => show 0 < (1:ℝ)/(j+1) by positivity)⟩
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact (h.comp hp).limsup_eq

end Covariance
end UV.ParityFinish
