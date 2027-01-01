import UV.EditionFour

/-! The four-source contraction on a finite family of transverse modes.
Raw tilted moments must exist locally in the two tested source directions.
This is needed for actual real derivatives, even on finite mode spaces. -/
noncomputable section
namespace UV.EditionTilt
open MeasureTheory LateFinish

/-- Take the two probe derivatives of the second charge derivative at
an arbitrary tilt. All unmarked and single-probe terms drop out. -/
theorem probes (B L R Q C E F G H : ℝ) :
    mixed (fun v u => logSecond (B+v*R+u*L)
      (Q+v*E+v^2*F+u*(C+2*v*H)+u^2*G)) / 2 = H-L*R := by
  have d := hasDerivAt_id' (0:ℝ)
  have e (v : ℝ) : deriv (fun u => logSecond (B+v*R+u*L)
      (Q+v*E+v^2*F+u*(C+2*v*H)+u^2*G)) 0 = C+2*v*H-2*(B+v*R)*L := by
    simp_rw [log_second]
    exact ((((d.mul_const (C+2*v*H)).const_add (Q+v*E+v^2*F)).add
      ((d.pow 2).mul_const G)).sub (((d.mul_const L).const_add (B+v*R)).pow 2)).deriv.trans
        (by ring)
  unfold mixed
  simp_rw [e]
  have a := (((d.const_mul 2).mul_const H).const_add C).sub
    ((((d.mul_const R).const_add B).const_mul 2).mul_const L)
  exact (congrArg (fun x => x / 2) a.deriv).trans (by ring)

variable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A ℓ : ι → Ω → ℝ) (M : ι → ι → Ω → ℝ)

def response (i j k l : ι) (v u : ℝ) :=
  let expect := fun W => raw μ (A k) (A l) W v u / raw μ (A k) (A l) (fun _ => 1) v u
  expect (M i j) - expect (ℓ i) * expect (ℓ j)

variable (ha : ∀ k, AEStronglyMeasurable (A k) μ)
  (m : ∀ k,(∫ x, A k x ∂μ) = 0) (t : ∀ i,(∫ x, ℓ i x ∂μ) = 0)
  (hw : ∀ k l, ExistsTwo μ (A k) (A l) (fun _ => 1))
  (hb : ∀ k l i, ExistsTwo μ (A k) (A l) (ℓ i))
  (hq : ∀ k l i j, ExistsTwo μ (A k) (A l) (M i j))

include ha m t hw hb hq in
theorem four (i j k l : ι) :
    let T := fun a b => ∫ x, A b x * ℓ a x ∂μ
    mixed (response μ A ℓ M i j k l) = (∫ x,A l x * (A k x * M i j x) ∂μ)
      - (∫ x,M i j x ∂μ)*(∫ x,A l x * A k x ∂μ) - (T i k*T j l+T i l*T j k) := by
  intro T
  have w := (two (ha k) (ha l) (hw k l)).2
  have u := (two (ha k) (ha l) (hb k l i)).2
  have v := (two (ha k) (ha l) (hb k l j)).2
  simp [m, Measure.real] at w
  rw [t i] at u
  rw [t j] at v
  exact connected (two (ha k) (ha l) (hq k l i j)).2 w u v

include ha m t hw hb hq in
theorem contraction [Fintype ι] :
    let B := ∫ x, ∑ i, ℓ i x * A i x ∂μ
    let V := logSecond B (∫ x, ∑ i, (∑ j, M i j x * A j x) * A i x ∂μ)
    let K := fun i j => ∫ x, M i j x ∂μ
    let D := fun i j => ∫ x, A i x * A j x ∂μ
    let T := fun i j => ∫ x, ℓ i x * A j x ∂μ
    V - (∑ i, ∑ j, D i j * K j i) =
      (∑ i, ∑ j, mixed (response μ A ℓ M i j i j)) + ∑ i, ∑ j, T i j * T j i := by
  intro B V K D T
  let Q := fun i j x => A j x * (A i x * M i j x)
  have q (i j) : Integrable (Q i j) μ := (two (ha i) (ha j) (hq i j i j)).1
  have b (i) : Integrable (fun x => ℓ i x * A i x) μ := by
    simpa [mul_comm] using (insert (ha i) (hb i i i).self_of_nhds).1
  have be : B = ∑ i, T i i := integral_finset_sum _ fun i _ => b i
  have ve : V = (∑ i, ∑ j, ∫ x, Q i j x ∂μ) - B^2 := by
    unfold V
    rw [log_second]
    congr 1
    have key (x) : (∑ i, (∑ j, M i j x * A j x) * A i x) = ∑ i, ∑ j, Q i j x := by
      simp only [Finset.sum_mul,Q]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [key]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => q i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun j _ => q i j
  have f (i j) : mixed (response μ A ℓ M i j i j) =
      (∫ x, Q i j x ∂μ) - D j i * K i j - (T i i * T j j + T i j * T j i) := by
    simpa only [Q,D,K,T,mul_comm] using four μ A ℓ M ha m t hw hb hq i j i j
  rw [ve,be,Finset.sum_comm (f := fun i j => D i j * K j i)]
  simp only [f,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  ring

end UV.EditionTilt
