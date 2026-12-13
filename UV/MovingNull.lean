import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

noncomputable section
namespace UV.MovingNull
open Filter Real Asymptotics
open scoped Topology ComplexInnerProductSpace

/-- Test the moving kernel against the fixed vectors n(e) and z=W T⁻¹ w.
Only derivatives on these vectors are used. H may be unbounded. -/
theorem null_variations {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (e : ℝ) (n dn ddn : ℝ → E) (H A B : ℝ → E → E)
    (W : D → E) (w v : D)
    (d : ∀ᶠ t in 𝓝 e, HasDerivAt n (dn t) t)
    (dd : HasDerivAt dn (ddn e) e)
    (h : ∀ᶠ t in 𝓝 e, HasDerivAt (fun x => H x (n e)) (A t (n e)) t)
    (hh : HasDerivAt (fun t => A t (n e)) (B e (n e)) e)
    (hz : HasDerivAt (fun x => H x (W v)) (A e (W v)) e)
    (kernel : ∀ᶠ t in 𝓝 e, H t (n t) = 0)
    (sym : ∀ᶠ t in 𝓝 e, ∀ y ∈ ({n e,W v} : Set E), ⟪n t,H t y⟫ = ⟪H t (n t),y⟫)
    (adj : ⟪n e,A e (W v)⟫ = ⟪A e (n e),W v⟫)
    (split : A e (n e) = ⟪n e,A e (n e)⟫ • n e + W w)
    (inverse : H e (W v) = W w)
    (iso : ⟪W w,W v⟫ = ⟪w,v⟫) :
    ⟪n e,A e (n e)⟫ = 0 ∧ (1/2:ℂ)*⟪n e,B e (n e)⟫ = ⟪w,v⟫ := by
  have test (y : E) (hy : y ∈ ({n e,W v} : Set E)) :
      (fun t => ⟪n t,H t y⟫) =ᶠ[𝓝 e] fun _ => (0:ℂ) := by
    filter_upwards [kernel,sym] with t ht st
    simp [st y hy,ht]
  have j : (fun t => ⟪n t,A t (n e)⟫ + ⟪dn t,H t (n e)⟫) =ᶠ[𝓝 e] fun _ => (0:ℂ) := by
    filter_upwards [d,h,(test (n e) (by simp)).eventuallyEq_nhds] with t dt ht et
    exact ((dt.inner ℂ ht).congr_of_eventuallyEq et.symm).unique (hasDerivAt_const t _)
  have k := kernel.self_of_nhds
  have first := j.self_of_nhds
  simp only [k,inner_zero_right,add_zero] at first
  have ae : A e (n e) = W w := by rw [split,first,zero_smul,zero_add]
  have u := ((d.self_of_nhds.inner ℂ hz).congr_of_eventuallyEq
    (test (W v) (by simp)).symm).unique (hasDerivAt_const e _)
  have q := (((d.self_of_nhds.inner ℂ hh).add (dd.inner ℂ h.self_of_nhds)).congr_of_eventuallyEq
    j.symm).unique (hasDerivAt_const e _)
  simp only [adj,ae,inverse,iso] at u
  simp only [k,inner_zero_right,ae,add_zero] at q
  exact ⟨first,by linear_combination (1/2:ℂ)*q - u⟩

/-- The field components are the smeared curls on the Euclidean plane.
The admixture need only be of first order. -/
def curvature {ι : Type*} [Fintype ι] (L : ℝ) (a : ι → ℝ) :=
  L^4 * ∑ i, a i ^ 2

theorem linear_change {f : ℝ → ℝ} (h : (fun x => f x - f 0) =O[𝓝 0] fun x => x)
    {g : ℝ → ℝ} (d : DifferentiableAt ℝ g (f 0)) :
    (fun x => g (f x) - g (f 0)) =O[𝓝 0] fun x => x := by
  have t : Tendsto f (𝓝 0) (𝓝 (f 0)) := by
    simpa using (h.trans_tendsto tendsto_id).add_const (f 0)
  exact (d.isBigO_sub.comp_tendsto t).trans h

theorem rough_mark_expansion {ι : Type*} [Fintype ι] (L : ℝ) (a : ℝ → ι → ℝ)
    (ha : ∀ i, (fun e => a e i - a 0 i) =O[𝓝 0] fun e => e) :
    (fun e => e*(1+tanh (e^2*curvature L (a e))) - e - e^3*curvature L (a 0))
      =O[𝓝 (0:ℝ)] (fun e => e^4) := by
  let H := fun e => curvature L (a e)
  have hH : (fun e => H e - H 0) =O[𝓝 0] fun e => e := by
    simp only [H,curvature,←mul_sub,←Finset.sum_sub_distrib]
    apply IsBigO.const_mul_left
    apply IsBigO.sum
    exact fun i _ => linear_change (f:=fun e => a e i) (ha i) (g:=fun x => x^2) (by fun_prop)
  have th : Tendsto H (𝓝 0) (𝓝 (H 0)) := by
    simpa using (hH.trans_tendsto tendsto_id).add_const (H 0)
  let X := fun e : ℝ => e^2*H e
  have x0 : X 0 = 0 := by simp [X]
  have ox : (fun e => X e - X 0) =O[𝓝 0] fun e => e := by
    have h := (isBigO_refl (fun e : ℝ => e) (𝓝 0)).mul
      ((tendsto_id.mul th).isBigO_one ℝ)
    simpa only [X,pow_two,zero_mul,sub_zero,mul_assoc,id_eq,mul_one] using h
  let G := fun x => dslope sinh 0 x / cosh x
  have dg : DifferentiableAt ℝ G (X 0) := by
    rw [x0]
    obtain ⟨p,hp⟩ := (Real.analyticAt_sinh (x:=0))
    exact hp.has_fpower_series_dslope_fslope.analyticAt.differentiableAt.div
      (Real.differentiableAt_cosh) (cosh_pos _).ne'
  have h := (isBigO_refl (fun e : ℝ => e^3) (𝓝 0)).mul
    ((((th.isBigO_one ℝ).mul (linear_change ox dg))).add
      (by simpa using hH : (fun e => H e - H 0) =O[𝓝 0] (fun e => (1:ℝ)*e)))
  apply h.congr' _ _
  · filter_upwards with e
    have s : X e * dslope sinh 0 (X e) = sinh (X e) := by
      simpa [smul_eq_mul] using sub_smul_dslope sinh 0 (X e)
    have q : G (X 0) = 1 := by simp [x0,G,dslope_same,Real.deriv_sinh]
    rw [q]
    change _ = e*(1+tanh (X e))-e-e^3*H 0
    rw [tanh_eq_sinh_div_cosh,←s]
    unfold G X
    ring
  · filter_upwards with e
    ring
end UV.MovingNull
