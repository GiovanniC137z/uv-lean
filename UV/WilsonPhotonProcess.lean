import Mathlib.Analysis.InnerProductSpace.GramMatrix
import UV.ContinueOSGaussianModification
import UV.ContinueOSPositiveWick

/-! Joint measurable interval readouts of a common real Gaussian Fourier
field. The geometry enters the test vector, not the probability law. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
variable {H Θ : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Θ]

def formCovariance (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : OSPositiveCovariance H where
  entry x y := inner ℝ x y
  pos s := Matrix.posSemidef_gram ℝ s

private theorem difference_variance {ν : Measure (H→ℝ)} (hW : OSWickMoments ν (fun v z => z v) (formCovariance H).entry)
    (u v : H) : Integrable (fun z => (z u-z v)^2) ν ∧ (∫ z,(z u-z v)^2 ∂ν)=‖u-v‖^2 := by
  have hi (a b : H) : Integrable (fun z : H→ℝ => z a*z b) ν := by
    exact (hW.integrable [a,b]).congr (.of_forall fun z => by simp [osMonomial])
  have hp (a b : H) : (∫ z : H→ℝ,z a*z b ∂ν)=inner ℝ a b := by
    simpa [osMonomial,osWickMoment,List.zipIdx,List.eraseIdx,formCovariance] using hW.moment 1 [a,b] (by simp)
  have eq : (fun z : H→ℝ => (z u-z v)^2)=fun z => z u*z u-2*(z u*z v)+z v*z v := by funext z; ring
  rw [eq]
  have hi' : Integrable (fun z : H→ℝ => z u*z u-2*(z u*z v)) ν := (hi u u).sub ((hi u v).const_mul 2)
  exact ⟨hi'.add (hi v v), by rw [integral_add hi' (hi v v),integral_sub (hi u u) ((hi u v).const_mul 2),
    integral_const_mul,hp,hp,hp,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_sub_sq_real]⟩

omit [InnerProductSpace ℝ H] in
private theorem simple_evaluation (s : SimpleFunc Θ H) :
    Measurable (fun p : Θ×(H→ℝ) => p.2 (s p.1)) := by
  letI := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : Countable (Set.range s) := s.finite_range.countable.to_subtype
  let r (x : Θ) : Set.range s := ⟨s x,Set.mem_range_self _⟩
  have hr : Measurable r := s.measurable.subtype_mk
  have eval : Measurable (fun p : (Set.range s)×(H→ℝ) => p.2 p.1.1) := by
    apply measurable_from_prod_countable_right
    intro v
    exact measurable_pi_apply v.1
  exact eval.comp ((hr.comp measurable_fst).prodMk measurable_snd)

/-- Replacing each Hilbert form by jointly measurable simple
approximations preserves every finite Gaussian marginal. -/
theorem joint_gaussian_readout (v : Θ→H) (hv : StronglyMeasurable v) :
    ∃ (ν : Measure (H→ℝ)) (Z : Θ→(H→ℝ)→ℝ), IsProbabilityMeasure ν ∧
      IsProjectiveLimit (α:=fun _ => ℝ) ν (formCovariance H).family ∧
      Measurable (fun p : Θ×(H→ℝ) => Z p.1 p.2) ∧ ∀ t, Z t =ᵐ[ν] (fun z => z (v t)) := by
  classical
  letI : Inhabited H := ⟨0⟩
  obtain ⟨ν,hν,_⟩ := osPositiveGaussianProcess (formCovariance H)
  haveI (S : Finset H) : IsProbabilityMeasure ((formCovariance H).family S) :=
    @OSPositiveCovariance.law_probability _ (formCovariance H) S _ (Classical.decEq _) Subtype.val
  have hW := osPositiveProcess_wick (formCovariance H) ν hν
  let δ (n : ℕ) := (1/2:ℝ)^n
  have approx (n : ℕ) (t : Θ) : ∃ k, ‖(hv.approx k) t-v t‖^2<δ n := by
    have h := (((hv.tendsto_approx t).sub_const (v t)).norm.pow 2)
    have lim : Tendsto (fun k => ‖(hv.approx k) t-v t‖^2) atTop (𝓝 0) := by simpa using h
    exact (lim.eventually_lt_const (by dsimp [δ]; positivity)).exists
  let q (n : ℕ) (t : Θ) := (hv.approx (Nat.find (approx n t))) t
  let f (n : ℕ) (p : Θ×(H→ℝ)) := p.2 (q n p.1)
  have hf (n : ℕ) : Measurable (f n) := by
    apply Measurable.find (f := fun k (p : Θ×(H→ℝ)) => p.2 (hv.approx k p.1))
      (p := fun k (p : Θ×(H→ℝ)) => ‖hv.approx k p.1-v p.1‖^2<δ n)
      (fun k => simple_evaluation (hv.approx k)) _ (fun p => approx n p.1)
    intro k
    exact measurableSet_lt (((hv.approx k).stronglyMeasurable.sub hv).norm.measurable.pow_const 2 |>.comp measurable_fst) measurable_const
  let Z (t : Θ) (z : H→ℝ) := limsup (fun n => f n (t,z)) atTop
  refine ⟨ν,Z,hν.isProbabilityMeasure,hν,Measurable.limsup hf,?_⟩
  intro t
  have hvv (n : ℕ) := difference_variance hW (q n t) (v t)
  have hh := osAe_square_error_zero ν (fun n z => z (q n t)-z (v t)) (fun n => (hvv n).1)
    (fun n => (hvv n).2.le.trans (Nat.find_spec (approx n t)).le)
  filter_upwards [hh] with z hz
  have hz' : Tendsto (fun n => f n (t,z)) atTop (𝓝 (z (v t))) := by simpa [f] using hz.add_const (z (v t))
  exact hz'.limsup_eq

end UV.WilsonCharge
