import UV.SquareNormal

/-! The four independent Gaussian hops decompose into one total vector and three independent bridge coordinates. Orthogonality is checked against the full characteristic function. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



def hops (σ : ℝ) (z : Quad) : Quad :=
  let u := U z.1
  let v := Vv z.1
  let w := W z.1
  let p := (σ/2) • z.2
  (((z1 σ u v w+p,z2 σ u v w+p),z3 σ u v w+p),z4 σ u v w+p)
def transpose (σ : ℝ) (z : Quad) : Quad :=
  let x := z.1.1.1
  let y := z.1.1.2
  let b := z.1.2
  let c := z.2
  ((((σ/2) • (y-x+b-c),(σ/2) • (x+y-b-c)),(σ/2) • (x-y+b-c)),(σ/2) • (x+y+b+c))

theorem hops_sum (σ : ℝ) (z : Quad) :
    (hops σ z).1.1.1+(hops σ z).1.1.2+(hops σ z).1.2+(hops σ z).2=(2*σ) • z.2 := by
  ext i
  simp [hops,z1,z2,z3,z4];ring

theorem hops_pair (σ : ℝ) (k z : Quad) : pairing k (hops σ z)=pairing (transpose σ k) z := by
  unfold pairing hops transpose z1 z2 z3 z4 U Vv W
  simp only [dot,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
  ring

theorem orthogonal (σ : ℝ) (k : Quad) :
    total (transpose σ k)=σ^2*total k := by
  unfold total pairing transpose
  simp only [dot,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem vector_dual (L : StrongDual ℝ V) : ∃ a,∀ y,L y=dot a y := by
  let a := fun i : Fin 4 => L.comp (.single ℝ (fun _ : Fin 4 => ℝ) i) 1
  refine ⟨a, fun y => ?_⟩
  rw [←ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin 4 => ℝ) L y]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (L.comp (.single ℝ (fun _ : Fin 4 => ℝ) i)).map_smul (y i) (1 : ℝ)
  simpa [a,smul_eq_mul,mul_comm] using h

theorem quad_dual (L : StrongDual ℝ Quad) : ∃ k,∀ y,L y=pairing k y := by
  let A := L.comp (ContinuousLinearMap.inl ℝ ((V×V)×V) V)
  let B := A.comp (ContinuousLinearMap.inl ℝ (V×V) V)
  obtain ⟨x,hx⟩ := vector_dual (B.comp (ContinuousLinearMap.inl ℝ V V))
  obtain ⟨y,hy⟩ := vector_dual (B.comp (ContinuousLinearMap.inr ℝ V V))
  obtain ⟨u,hu⟩ := vector_dual (A.comp (ContinuousLinearMap.inr ℝ _ _))
  obtain ⟨v,hv⟩ := vector_dual (L.comp (ContinuousLinearMap.inr ℝ _ _))
  refine ⟨(((x,y),u),v),fun z => ?_⟩
  rw [pairing,←hx,←hy,←hu,←hv,B.comp_inl_add_comp_inr,A.comp_inl_add_comp_inr,L.comp_inl_add_comp_inr]

theorem physical (σ : ℝ) : MeasurePreserving (hops σ) iid (four σ) := by
  have hm : Measurable (hops σ) := by
    unfold hops z1 z2 z3 z4 U Vv W
    fun_prop
  refine ⟨hm,Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  obtain ⟨k,hk⟩ := quad_dual L
  rw [charFunDual_apply,integral_map hm.aemeasurable (by fun_prop),charFunDual_apply]
  simp_rw [hk,hops_pair]
  change (∫ z,osc (pairing (transpose σ k) z) ∂iid) = ∫ z,osc (pairing k z) ∂four σ
  rw [iid_char,orthogonal,four_char]

end UV.ClosedSquare
