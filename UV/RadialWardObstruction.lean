import UV.RadialWardVolume

/-! Absolute two-vertex graph tests. The contraction is formed at common
momentum before integration. There is no assumption on contact terms. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard

variable {F : ℝ → ℝ} {G : Vertex} {e m b : ℝ}

def total (F : ℝ → ℝ) (m e : ℝ) (G : Vertex) (k : DiracMomentum) : ℝ :=
  ∑ i, ∑ j, ‖component F m e G k k i j‖

theorem tangent_lower (hw : Compatible F m G) (hm : 0 < m)
    (hf : ∀ x, 0 < x → 0 < F x)
    (hd : ∀ x, 0 < x → DifferentiableAt ℝ F x)
    (hc : ∀ k : DiracMomentum, k ≠ 0 → ∀ i,
      ContinuousAt (fun q : DiracMomentum × DiracMomentum => G q.1 q.2 i) (k,k))
    (e : ℝ) {k : DiracMomentum} (hk : k ≠ 0) :
    4*e^2 / (‖k‖^2+m^2) ≤ total F m e G k := by
  obtain ⟨v,hv⟩ := normal_unit k
  have he := tangent_probe hw hm hk (hf _ (by positivity)).ne' (hd _ (by positivity))
    (hc k hk) e v ((real_inner_comm _ _).trans hv)
  have hb (j : Fin 4) : ‖(v.val j : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le v.val j).trans_eq v.property
  rw [←Real.norm_of_nonneg (by positivity : 0 ≤ 4*e^2/(‖k‖^2+m^2)),←Complex.norm_real,←he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hb i) (norm_nonneg _) (hb j))

theorem tangent_growth (hw : Compatible F m G) (hm : 0 < m) (he : e ≠ 0)
    (hf : ∀ x, 0 < x → 0 < F x)
    (hd : ∀ x, 0 < x → DifferentiableAt ℝ F x)
    (hc : ∀ k : DiracMomentum, k ≠ 0 → ∀ i,
      ContinuousAt (fun q : DiracMomentum × DiracMomentum => G q.1 q.2 i) (k,k)) :
    QuadraticGrowth (total F m e G) ∧
    ∃ i j, ¬ Integrable (fun k => component F m e G k k i j) := by
  obtain ⟨n,_⟩ := normal_unit 0
  have h : QuadraticGrowth (total F m e G) := by
    refine quadratic_of_band n (by positivity : 0 < e^2/2) ?_
    have hv : Tendsto (fun q : Ray => ‖q.2‖) (rays n) (𝓝 1) := by
      simpa only [n.property] using
        (show Tendsto (fun q : Ray => q.2) (rays n) (𝓝 n.val) from tendsto_snd).norm
    have hr : Tendsto (fun q : Ray => q.1) (rays n) atTop := tendsto_fst
    filter_upwards [hv.eventually (Ioo_mem_nhds zero_lt_one (by norm_num : (1:ℝ)<2)),
      hr.eventually (eventually_ge_atTop m)] with q hq hq'
    have h₁ : 0 < q.1 := hm.trans_le hq'
    have h₂ : 0 < ‖q.2‖ := hq.1
    have hk : 0 < ‖base q‖ := by rw [base,norm_smul,Real.norm_of_nonneg h₁.le]; exact mul_pos h₁ h₂
    have hu : ‖base q‖ ≤ 2*q.1 := by
      rw [base,norm_smul,Real.norm_of_nonneg h₁.le,mul_comm]
      exact mul_le_mul_of_nonneg_right hq.2.le h₁.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (tangent_lower hw hm hf hd hc e (norm_pos_iff.mp hk)) (sq_nonneg q.1))
    have hb : ‖base q‖^2 + m^2 ≤ 8*q.1^2 := by
      nlinarith [pow_le_pow_left₀ hk.le hu 2,pow_le_pow_left₀ hm.le hq' 2]
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg e)]
  refine ⟨h,?_⟩
  by_contra! hi
  exact h.diverges (integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => (hi i j).norm)

theorem fixed_growth (hw : Compatible F m G) (hm : 0 < m) (hb : 0 < b) (he : e ≠ 0)
    (hf : ∀ x, 0 < x → 0 < F x) (hs : TailSlope (potential F m b))
    {P : DiracMomentum} (hp : P ≠ 0) :
    QuadraticGrowth (fun k => ‖probe F m e G P k (k+P)‖) ∧
    ∃ i j, ¬ Integrable (fun k => component F m e G k (k+P) i j) := by
  obtain ⟨n,hn⟩ := normal_unit P
  have ht := transverse_limit hw hm hb hf hs e hp n hn
  have hh : 0 < 4*e^2*‖P‖^2 := by positivity
  have h : QuadraticGrowth (fun k => ‖probe F m e G P k (k+P)‖) := by
    refine quadratic_of_band n (half_pos hh) ?_
    filter_upwards [ht.eventually (Ioi_mem_nhds (half_lt_self hh))] with q hq
    exact le_trans (le_of_lt hq) (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _))
  refine ⟨h,?_⟩
  by_contra! hi
  apply h.diverges
  exact (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (hi i j).const_mul ((P i : ℂ)*(P j : ℂ))).norm

end UV.SectorPlane.RadialWard
