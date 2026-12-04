import UV.ExpandedRadialOperator
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
Positivity is derived from the differential equation of the actual
Green eigenmodes and their endpoint traces.  The maximum principle
excludes every nonpositive eigenvalue; Hilbert-basis expansion then
proves positivity for arbitrary vectors.
-/

noncomputable section

open Real Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology InnerProductSpace

namespace UV.ExpandedRadialOperator

theorem scalar_barrier_principle {h : ℝ} (f g : ℝ → ℝ)
    (hc : ContinuousOn f (Icc 0 h)) (h₀ : 0 ≤ f 0) (h₁ : 0 ≤ f h)
    (hd : ∀ x ∈ Ioo 0 h,HasDerivAt f (g x) x) (hg : ∀ x ∈ Ioo 0 h, f x < 0 → ∃ z, z < 0 ∧ HasDerivAt g z x) :
    ∀ r ∈ Icc 0 h,0 ≤ f r := by
  intro r hr
  by_contra! hneg
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨r,hr⟩ hc
  have hn : f x < 0 := (hmin hr).trans_lt hneg
  have hxl : 0 < x := lt_of_le_of_ne hx.1 fun he => by rw [←he] at hn; linarith
  have hxr : x < h := lt_of_le_of_ne hx.2 fun he => by rw [he] at hn; linarith
  have hxx := Icc_mem_nhds hxl hxr
  have hz := (hmin.isLocalMin hxx).hasDerivAt_eq_zero (hd x ⟨hxl,hxr⟩)
  have he := (hd x ⟨hxl,hxr⟩).continuousAt (Iio_mem_nhds hn)
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp he
  let b := min (x+ε/2) ((x+h)/2)
  have hxb : x < b := lt_min (by linarith) (by linarith)
  have hbh : b < h := (min_le_right ..).trans_lt (by linarith)
  have hwin {t : ℝ} (ht : t ∈ Icc x b) : t ∈ Ioo 0 h := ⟨hxl.trans_le ht.1,ht.2.trans_lt hbh⟩
  have hfn {t : ℝ} (ht : t ∈ Icc x b) : f t < 0 := by
    apply hε'
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2.trans (min_le_left (x+ε/2) ((x+h)/2))]
  have hga : StrictAntiOn g (Icc x b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x b)
    · intro t ht
      obtain ⟨_,_,H⟩ := hg t (hwin ht) (hfn ht)
      exact H.continuousAt.continuousWithinAt
    · intro t ht
      have h := interior_subset ht
      obtain ⟨_,hb,H⟩ := hg t (hwin h) (hfn h)
      rwa [H.deriv]
  have hfa : StrictAntiOn f (Icc x b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x b) (hc.mono fun _ h => ⟨(hwin h).1.le,(hwin h).2.le⟩)
    intro t ht
    have ht' := interior_subset ht
    rw [(hd t (hwin ht')).deriv,←hz]
    exact hga ⟨le_rfl,hxb.le⟩ ht' (by rw [interior_Icc] at ht; exact ht.1)
  exact (hfa ⟨le_rfl,hxb.le⟩ ⟨hxb.le,le_rfl⟩ hxb).not_ge (hmin ⟨hxl.le.trans hxb.le,hbh.le⟩)

/-- A continuous Dirichlet solution of `u'' = q u` for strictly positive
`q` vanishes.  No regularity at the singular endpoint is assumed. -/
theorem positivePotential_dirichlet_unique (q u g : ℝ → ℝ)
    (hq : ∀ x ∈ Ioo 0 1, 0 < q x)
    (hC : ContinuousOn u (Icc 0 1)) (h0 : u 0 = 0) (h1 : u 1 = 0)
    (hu : ∀ x ∈ Ioo 0 1, HasDerivAt u (g x) x)
    (hg : ∀ x ∈ Ioo 0 1, HasDerivAt g (q x * u x) x) :
    ∀ r ∈ Icc 0 1, u r = 0 := by
  have hp := scalar_barrier_principle u g hC (by simp [h0]) (by simp [h1]) hu
    (fun x hx hn => ⟨_, mul_neg_of_pos_of_neg (hq x hx) hn, hg x hx⟩)
  have hn := scalar_barrier_principle (fun x => -u x) (fun x => -g x) hC.neg
    (by simp [h0]) (by simp [h1]) (fun x hx => (hu x hx).neg)
    (fun x hx hn => ⟨_, neg_lt_zero.mpr (mul_pos (hq x hx) (neg_lt_zero.mp hn)),
      (hg x hx).neg⟩)
  intro r hr
  exact le_antisymm (neg_nonneg.mp (hn r hr)) (hp r hr)

/-- Every nonzero Green eigenvector has a strictly positive eigenvalue,
derived from its classical ODE representative. -/
theorem greenOperator_eigenvalue_pos {c e : ℝ} (hc : 0 < c)
    {f : RealRadialL2} (hf : f ≠ 0) (he : greenOperator hc f = e • f) :
    0 < e := by
  have hen : e ≠ 0 := eigenvalue_ne_zero _ (greenOperator_injective hc) hf he
  obtain ⟨u, g, hC, h0, h1, hfu, hu, hg⟩ := greenOperator_classical_mode hc hen f he
  by_contra! hneg
  have hq (x : ℝ) (hx : x ∈ Ioo 0 1) : 0 < potential (3*c) x - e⁻¹ := by
    have hV : 0 < potential (3*c) x := by
      have hx0 := hx.1
      dsimp [potential]
      positivity
    linarith [inv_nonpos.mpr hneg]
  have hz := positivePotential_dirichlet_unique (fun x => potential (3*c) x-e⁻¹)
    u g hq hC.continuousOn h0 h1 hu hg
  apply hf
  apply Lp.ext
  filter_upwards [hfu, ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc,
    Lp.coeFn_zero ℝ 2 radialMeasure] with r hr hR hZ
  exact hr.trans ((hz r ⟨hR.1.le, hR.2⟩).trans hZ.symm)

/-- Spectral expansion of the concrete Green quadratic form. -/
theorem greenOperator_spectral_form {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (f : RealRadialL2) :
    HasSum (fun i => e i * ⟪b i, f⟫_ℝ ^ 2) ⟪greenOperator hc f, f⟫_ℝ := by
  convert b.hasSum_inner_mul_inner (greenOperator hc f) f using 1
  funext i
  have hS := greenOperator_symmetric hc f (b i)
  change ⟪greenOperator hc f, b i⟫_ℝ = ⟪f, greenOperator hc (b i)⟫_ℝ at hS
  rw [hS, he, inner_smul_right, real_inner_comm f (b i)]
  ring

theorem greenOperator_nonneg {c : ℝ} (hc : 0 < c) (f : RealRadialL2) :
    0 ≤ ⟪greenOperator hc f, f⟫_ℝ := by
  obtain ⟨ι, b, e, he⟩ := greenOperator_eigenbasis hc
  rw [← (greenOperator_spectral_form hc b e he f).tsum_eq]
  exact tsum_nonneg
    (fun i => mul_nonneg (greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)).le
      (sq_nonneg _))

theorem greenOperator_isPositive {c : ℝ} (hc : 0 < c) :
    (greenOperator hc).IsPositive := by
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, LinearMap.isPositive_iff]
  exact ⟨greenOperator_symmetric hc, greenOperator_nonneg hc⟩

theorem radialOperator_nonneg {c : ℝ} (hc : 0 < c)
    (u : (radialOperator hc).domain) : 0 ≤ ⟪radialOperator hc u, (u : RealRadialL2)⟫_ℝ := by
  rw [← green_radialOperator hc u, real_inner_comm]
  exact greenOperator_nonneg hc (radialOperator hc u)

end UV.ExpandedRadialOperator
