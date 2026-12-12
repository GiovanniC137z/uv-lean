import UV.LocalFinishAlgebra

/-! Two independent readouts on the chosen four-plane. The path
operators need only be integrable on each tested vector. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Real
open scoped ComplexConjugate

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (μ : Measure Ω)
    (x : Fin 4 → Ω → ℂ) (V : Ω → E →L[ℂ] E) (T : Fin 4 → E →L[ℂ] E)

def areaWord (i j : Fin 4) (u : E) :=
  ∫ a,∫ b, (x i a*x j b-x j a*x i b) • (V a (V b u)-V b (V a u)) ∂μ ∂μ

theorem area_commutator
    (hi : ∀ i u,Integrable (fun a => x i a • V a u) μ)
    (ht : ∀ i u,T i u=∫ a,x i a • V a u ∂μ) (i j : Fin 4) (u : E) :
    areaWord μ x V i j u = (2:ℂ) • (T i (T j u)-T j (T i u)) := by
  have row (a : Ω) :
      (∫ b, (x i a*x j b-x j a*x i b) • (V a (V b u)-V b (V a u)) ∂μ) =
      (x i a • V a (T j u)-x j a • V a (T i u))-
      (T j (x i a • V a u)-T i (x j a • V a u)) := by
    have h (r : ℂ) (k : Fin 4) :
        Integrable (fun b => (r*x k b) • V a (V b u)) μ ∧
        Integrable (fun b => (r*x k b) • V b (V a u)) μ := by
      simp_rw [mul_smul]
      have hm : Integrable (fun b => x k b • V a (V b u)) μ :=
        ((V a).integrable_comp (hi k u)).congr (.of_forall fun b => map_smul (V a) _ _)
      exact ⟨hm.fun_smul r,(hi k _).fun_smul r⟩
    have h1 (r : ℂ) (k : Fin 4) :
        (∫ b,(r*x k b) • V a (V b u) ∂μ)=r • V a (T k u) := by
      rw [ht,←(V a).integral_comp_comm (hi k u)]
      simp_rw [map_smul,mul_smul,integral_smul]
    have h2 (r : ℂ) (k : Fin 4) :
        (∫ b,(r*x k b) • V b (V a u) ∂μ)=T k (r • V a u) := by
      rw [map_smul,ht]
      simp_rw [mul_smul,integral_smul]
    have ia := h (x i a) j
    have ib := h (x j a) i
    simp_rw [smul_sub,sub_smul]
    have ifst : Integrable (fun b => (x i a*x j b) • V a (V b u)-
        (x j a*x i b) • V a (V b u)) μ := ia.1.sub ib.1
    have isnd : Integrable (fun b => (x i a*x j b) • V b (V a u)-
        (x j a*x i b) • V b (V a u)) μ := ia.2.sub ib.2
    rw [integral_sub ifst isnd,integral_sub ia.1 ib.1,integral_sub ia.2 ib.2,h1,h1,h2,h2]
  have ip : Integrable (fun a => x i a • V a (T j u)-x j a • V a (T i u)) μ :=
    (hi i _).sub (hi j _)
  have ir (k l : Fin 4) : Integrable (fun a => T k (x l a • V a u)) μ :=
    (T k).integrable_comp (hi l u)
  have is : Integrable (fun a => T j (x i a • V a u)-T i (x j a • V a u)) μ :=
    (ir j i).sub (ir i j)
  unfold areaWord
  simp_rw [row]
  rw [integral_sub ip is,integral_sub (hi i _) (hi j _),integral_sub (ir j i) (ir i j),
    (T j).integral_comp_comm (hi i _),(T i).integral_comp_comm (hi j _),
    ←ht,←ht,←ht,←ht,two_smul]
  abel

def rectMoment (g : Ω → ℂ) (i j : Fin 4) := ∫ a,x i a*x j a*g a ∂μ

theorem area_square (g : Ω → ℂ)
    (hi : ∀ i j, Integrable (fun a => x i a*x j a*g a) μ)
    (i j r s : Fin 4) :
    (∫ a,∫ b,(x i a*x j b-x j a*x i b)*(x r a*x s b-x s a*x r b)*g a*g b ∂μ ∂μ) =
      2*(rectMoment μ x g i r*rectMoment μ x g j s-rectMoment μ x g i s*rectMoment μ x g j r) := by
  let F := fun i j a => x i a*x j a*g a
  have row (a : Ω) : (∫ b,(x i a*x j b-x j a*x i b)*(x r a*x s b-x s a*x r b)*g a*g b ∂μ) =
      (F i r a*rectMoment μ x g j s-F i s a*rectMoment μ x g j r)-
      (F j r a*rectMoment μ x g i s-F j s a*rectMoment μ x g i r) := by
    have h (b) : (x i a*x j b-x j a*x i b)*(x r a*x s b-x s a*x r b)*g a*g b =
        (F i r a*F j s b-F i s a*F j r b)-(F j r a*F i s b-F j s a*F i r b) := by
      unfold F; ring
    simp_rw [h]
    have ip (u v k l : Fin 4) : Integrable (fun b => F u v a*F k l b) μ :=
      (hi k l).const_mul _
    have iq (u v : Fin 4) : Integrable
        (fun b => F u r a*F v s b-F u s a*F v r b) μ :=
      (ip _ _ _ _).sub (ip _ _ _ _)
    rw [integral_sub (iq i j) (iq j i),integral_sub (ip _ _ _ _) (ip _ _ _ _),
      integral_sub (ip _ _ _ _) (ip _ _ _ _)]
    simp_rw [integral_const_mul]
    rfl
  simp_rw [row]
  have ip (u v k l : Fin 4) : Integrable (fun a => F u v a*rectMoment μ x g k l) μ :=
    (hi u v).mul_const _
  have iq (u v : Fin 4) : Integrable
      (fun a => F u r a*rectMoment μ x g v s-F u s a*rectMoment μ x g v r) μ :=
    (ip _ _ _ _).sub (ip _ _ _ _)
  rw [integral_sub (iq i j) (iq j i),integral_sub (ip _ _ _ _) (ip _ _ _ _),
    integral_sub (ip _ _ _ _) (ip _ _ _ _)]
  simp_rw [integral_mul_const]
  unfold rectMoment F
  ring

/-- Raw rectangle coefficient i/(8mL⁴) at m=1/L, keeping both path
orders inside the integral. -/
theorem rect_polar
    (hi : ∀ i u,Integrable (fun a => x i a • V a u) μ)
    (ht : ∀ i u,T i u=∫ a,x i a • V a u ∂μ)
    (σ : Fin 4 → Fin 4 → E →ₗ[ℂ] E) (u : E) (L : ℂ) (hl : L≠0) :
    (Complex.I/(8*L⁻¹*L^4)) •
      (∑ i,∑ j,σ i j (areaWord μ x V i j u)) =
    (Complex.I/(4*L^3)) •
      (∑ i,∑ j,σ i j (T i (T j u)-T j (T i u))) := by
  simp_rw [area_commutator μ x V T hi ht,map_smul,←Finset.smul_sum]
  rw [smul_smul,show Complex.I/(8*L⁻¹*L^4)*2=Complex.I/(4*L^3) by field_simp;norm_num]

/-- Antisymmetry in the two spin slots combines the four products of
second moments. This is entrywise, so any spin representation works. -/
theorem rect_spin (g : Ω → ℂ)
    (hi : ∀ i j, Integrable (fun a => x i a*x j a*g a) μ)
    (σ : Fin 4 → Fin 4 → ℂ) (hs : ∀ i j,σ j i= -σ i j)
    (r s : Fin 4) :
    (∑ i,∑ j,σ i j*
      ∫ a,∫ b,(x i a*x j b-x j a*x i b)*(x r a*x s b-x s a*x r b)*g a*g b ∂μ ∂μ) =
      4*∑ i,∑ j,σ i j*rectMoment μ x g r i*rectMoment μ x g s j := by
  let M := rectMoment μ x g
  have ms (i j) : M i j=M j i := by
    unfold M rectMoment; simp_rw [mul_comm (x i _) (x j _)]
  let q := fun i j => σ i j*M r i*M s j
  have e (i j) : σ i j*(2*(M i r*M j s-M i s*M j r))=2*(q i j+q j i) := by
    unfold q
    rw [hs i j,ms i r,ms j s,ms i s,ms j r];ring
  simp_rw [area_square μ x g hi]
  change (∑ i,∑ j, σ i j*(2*(M i r*M j s-M i s*M j r)))=4*∑ i,∑ j,q i j
  simp_rw [e,←Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => q j i)]
  ring

theorem rect_vertex (g : Ω → ℂ)
    (hi : ∀ i j, Integrable (fun a => x i a*x j a*g a) μ)
    (σ : Fin 4 → Fin 4 → ℂ) (hs : ∀ i j,σ j i= -σ i j)
    (Q : Fin 4 → ℂ) (s : Fin 4) (e lam m L : ℂ) :
    Complex.I*lam/(8*m*L^4)*(Complex.I*e)*Complex.I*
      (∑ r,Q r * ∑ i,∑ j,σ i j*
        ∫ a,∫ b,(x i a*x j b-x j a*x i b)*(x r a*x s b-x s a*x r b)*g a*g b ∂μ ∂μ) =
    -(Complex.I*e*lam)/(2*m*L^4) *
      (∑ r,Q r * ∑ i,∑ j,σ i j*rectMoment μ x g r i*rectMoment μ x g s j) := by
  simp_rw [rect_spin μ x g hi σ hs, mul_left_comm (Q _) (4:ℂ),←Finset.mul_sum]
  rw [←mul_assoc]
  congr 1
  have hh : Complex.I*lam/(8*m*L^4)*(Complex.I*e)*Complex.I*4 =
      Complex.I^2*(Complex.I*lam/(8*m*L^4)*e*4) := by ring
  rw [hh,Complex.I_sq]
  ring


def intervalPhase (t : ℂ) := ∫ u in (0:ℝ)..1, Complex.exp (u*(Complex.I*t))

theorem interval_phase (t : ℂ) :
    Complex.exp (Complex.I*t)-1=Complex.I*t*intervalPhase t := by
  let f := fun u : ℝ => Complex.exp (u*(Complex.I*t))
  have h (u : ℝ) : HasDerivAt f (Complex.I*t*f u) u := by
    simpa [f,mul_comm] using (((hasDerivAt_id' (u:ℂ)).mul_const (Complex.I*t)).cexp.comp_ofReal)
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun u => (h u).continuousAt)
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=1) (fun u _ => h u)
    ((continuous_const.mul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at a
  simpa [f,intervalPhase] using a.symm

theorem line_difference (A B a b : ℂ) :
    (a*intervalPhase A+Complex.exp (Complex.I*A)*b*intervalPhase B)-
      (b*intervalPhase B+Complex.exp (Complex.I*B)*a*intervalPhase A) =
    Complex.I*intervalPhase A*intervalPhase B*(A*b-B*a) := by
  have ha := sub_eq_iff_eq_add.mp (interval_phase A)
  have hb := sub_eq_iff_eq_add.mp (interval_phase B)
  rw [ha,hb]; ring

end UV.LocalLaws
