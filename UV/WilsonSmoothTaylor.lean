import UV.WilsonSmoothMeasure

/-! Taylor factorials for the partition, probe numerator and normalized
answer. The cutoff on the identified graph family can depend jointly
on every carrier slot and every vacuum subtraction term. -/
noncomputable section
namespace UV.WilsonCharge.Bare
open MeasureTheory Filter UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Topology

def Family.stable (a : Family) (c : ℂ) :=
  a.sums c ∧ ∀ (cut : ℕ→a.idx→ℂ) (B : ℝ), (∀ n i,‖cut n i‖≤B) →
    (∀ i,Tendsto (fun n => cut n i) atTop (𝓝 1)) →
    Tendsto (fun n => ∑' i,cut n i*a.term i) atTop (𝓝 c)

theorem Family.sums.stable {a : Family} {c : ℂ} (s : a.sums c) : a.stable c := by
  refine ⟨s,?_⟩
  intro cut B bd lim
  rw [←s.2.tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (s.1.mul_left B)
  · intro i
    simpa only [one_mul] using (lim i).mul_const (a.term i)
  · exact .of_forall fun n i => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (bd n i) (norm_nonneg _)

def Family.divide (a : Family) (n : ℕ) :=
  (Family.constant ((n.factorial:ℂ)⁻¹)).mul a

theorem Family.sums.taylor {a : Family} {c : ℂ} (s : a.sums c) (n : ℕ) :
    (a.divide n).stable ((n.factorial:ℝ)⁻¹ • c) ∧
    c=(n.factorial:ℝ) • ∑' i,(a.divide n).term i := by
  have h : (a.divide n).sums ((n.factorial:ℝ)⁻¹ • c) := by
    rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
    exact (Family.sums.const _).mul s
  refine ⟨h.stable,?_⟩
  rw [h.2.tsum_eq,smul_inv_smul₀ (show (n.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero n)]

variable {m w : ℝ} {L : Law} {W : Weight} {S : Propagator}

theorem Agreement.taylor (h : Agreement m w L W S) (n : ℕ) :
    let P := partition L W
    let A := (raw noTests L m w empty empty n).divide n
    A.stable (Complex.ofReal (taylorCoeffWithin P n Set.univ 0)) ∧
    Complex.ofReal (iteratedDeriv n P 0)=(n.factorial:ℝ) • ∑' i,A.term i ∧
    ∀ {J : Type} [Fintype J] [DecidableEq J] {b : ℕ} (u v : J→ChargedSpace) (t : Boundary b),
      let Q := numerator t L W S u v
      let N := fun e => Q e/(P e:ℂ)
      let B := (raw t L m w u v n).divide n
      let C := normalized t L m w u v n
      B.stable (taylorCoeffWithin Q n Set.univ 0) ∧
      iteratedDeriv n Q 0=(n.factorial:ℝ) • ∑' i,B.term i ∧
      C.stable (taylorCoeffWithin N n Set.univ 0) ∧
      iteratedDeriv n N 0=(n.factorial:ℝ) • ∑' i,C.term i := by
  intro P A
  have z := (h.2.2.1 n).taylor n
  refine ⟨?_,z.2,?_⟩
  · rw [taylorCoeffWithin,iteratedDerivWithin_univ,smul_eq_mul,Complex.ofReal_mul,← Complex.real_smul]
    exact z.1
  intro J _ _ b u v t Q N B C
  obtain ⟨q,r,c,_⟩ := (h.2.2.2 u v t).2.2 n
  rw [taylorCoeffWithin,iteratedDerivWithin_univ]
  exact ⟨(q.taylor n).1,(q.taylor n).2,r.stable,c⟩

end UV.WilsonCharge.Bare
