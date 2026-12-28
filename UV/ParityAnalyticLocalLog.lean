import UV.ParityAnalyticTrace
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The local trace logarithm is holomorphic as a function of the
entries, even when distinct flavor matrices fail to commute. Its
exponential and its adjoint branch are determined without an
eigenvector basis. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {n : ℕ} {A : ℂ → Mat n} {x : ℂ}

theorem trace_reflect (M : Mat n) (hm : Negative M) :
    traceLog Mᴴ=conj (traceLog M) := by
  let g := fun i => conj (eigen M i)
  have hr : roots g=Mᴴ.charpoly.roots := by
    apply (det_eq_iff _ _).mp
    intro z
    have hs : (Matrix.scalar (Fin n) (conj z))ᴴ=Matrix.scalar (Fin n) z := by
      ext i j
      by_cases h : i=j
      · subst j;simp [Matrix.scalar_apply]
      simp [Matrix.scalar_apply,Matrix.diagonal_apply,h,Ne.symm h]
    have he := congrArg (conj : ℂ → ℂ) ((det_eq_iff _ _).mpr (roots_eigen M) (conj z))
    change star (Matrix.scalar (Fin n) (conj z)-M).det=_ at he
    rw [← Matrix.det_conjTranspose,Matrix.conjTranspose_sub,hs] at he
    simpa only [map_prod,map_sub,starRingEnd_self_apply,g] using he
  rw [←trace_unordered hr,traceLog,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Complex.log_conj _ (ne_of_lt ((Complex.arg_neg_iff.mpr
    ((im_sign M i).1 hm)).trans Real.pi_pos))

theorem det_diff (h : ∀ i j,DifferentiableAt ℂ (fun z => A z i j) x) :
    DifferentiableAt ℂ (fun z => (A z).det) x := by
  simp_rw [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.mul (differentiableAt_const _)
  exact DifferentiableAt.fun_finset_prod fun i _ => h _ _

theorem lift_exp_diff {f : ℂ → ℂ} (hf : ContinuousAt f x)
    (he : DifferentiableAt ℂ (fun z => Complex.exp (f z)) x) : DifferentiableAt ℂ f x := by
  let w := fun z => f z-f x
  have hw : w x=0 := sub_self _
  have hc : ContinuousAt w x := hf.sub continuousAt_const
  have hb : ∀ᶠ z in 𝓝 x,(w z).im∈Ioo (-Real.pi) Real.pi :=
    (Complex.continuous_im.continuousAt.comp hc).eventually
      (Ioo_mem_nhds (by simp [hw,Real.pi_pos]) (by simp [hw,Real.pi_pos]))
  have hd : DifferentiableAt ℂ (fun z => Complex.exp (w z)) x := by
    simp only [w,Complex.exp_sub]
    exact he.div_const _
  have hh := hd.clog (by simp [hw,Complex.one_mem_slitPlane])
  apply (hh.add_const (f x)).congr_of_eventuallyEq
  filter_upwards [hb] with z hz
  rw [Complex.log_exp hz.1 hz.2.le]
  exact (sub_add_cancel _ _).symm

theorem trace_diff (hc : ContinuousAt A x)
    (h : ∀ i j,DifferentiableAt ℂ (fun z => A z i j) x)
    (hn : ∀ᶠ z in 𝓝 x,Clear (A z)) :
    DifferentiableAt ℂ (fun z => traceLog (A z)) x :=
  lift_exp_diff ((trace_cont hn.self_of_nhds).comp hc)
    ((det_diff h).congr_of_eventuallyEq (hn.mono fun _ hz => exp_traceLog hz))

end UV.ParityFinish
