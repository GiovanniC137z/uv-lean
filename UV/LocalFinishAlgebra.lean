import UV.LocalFinishLaws
import UV.ContinueThinCurrent

/-! Finite-rank and closed-current reductions in the bare comparisons. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Real Filter
open scoped ENNReal Topology ComplexConjugate

section Mass
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (h d : E) (R : E →ₗ[ℂ] E) (x z : ℂ)

/-- The free inverse is diagonal with entries 1/x and R. In the
difference of the mass squares d=Dh, hence the unbounded diagonal
entry D cancels before multiplication by the free inverse. -/
def massPerturb (p : ℂ × E) : ℂ × E :=
  (z^2*inner ℂ h d*p.1 + z*inner ℂ d p.2,(z*p.1) • d)

def massRatio (p : ℂ × E) := p + massPerturb h d z (p.1/x, R p.2)

def frame (d : E) (a : Fin 2 → ℂ) := (a 0,a 1 • d)

def massMatrix := !![1+z^2*inner ℂ h d/x,z*inner ℂ d (R d);z/x,1]

theorem frame_injective (hd : d≠0) : Function.Injective (frame d) := by
  intro a b h
  have s : a 1 • d=b 1 • d := congrArg Prod.snd h
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact smul_left_injective ℂ hd s

/-- The span of the two frame vectors contains the entire range of
the perturbation. It suffices to take this two-dimensional determinant. -/
theorem mass_frame :
    (∀ p, massRatio h d R x z p - p ∈ Set.range (frame d)) ∧
    (∀ a, massRatio h d R x z (frame d a) =
      frame d ((massMatrix h d R x z).mulVec a)) := by
  constructor
  · intro p
    refine ⟨![z^2*inner ℂ h d*(p.1/x)+z*inner ℂ d (R p.2),z*(p.1/x)],?_⟩
    rw [massRatio,add_sub_cancel_left]
    rfl
  intro a
  ext
  · simp [massRatio,massPerturb,frame,massMatrix,Matrix.mulVec,dotProduct,
      Fin.sum_univ_two,inner_smul_right]; ring
  · simp [massRatio,massPerturb,frame,massMatrix,Matrix.mulVec,dotProduct,
      Fin.sum_univ_two,add_smul,div_mul_eq_mul_div,mul_div_assoc]
    module

/-- For the resolvent of a symmetric mass operator, it suffices to
know (x+D)R d=d, <h,D R d>=<d,R d> and D R h=R d.
No boundedness of D on the whole Hilbert space is used. -/
theorem mass_sew (D : E → E) (dh : D h=d)
    (res : x • R d + D (R d)=d) (sym : inner ℂ h (D (R d))=inner ℂ (D h) (R d))
    (comm : D (R h)=R d) (hx : x≠0) :
    (massMatrix h d R x z).det = 1+z^2*inner ℂ h (D (R h)) := by
  have t := congrArg (inner ℂ h) res
  rw [inner_add_right,inner_smul_right,sym,dh] at t
  rw [Matrix.det_fin_two,comm]
  change (1+z^2*inner ℂ h d/x)*1 - z*inner ℂ d (R d)*(z/x)=_
  rw [← t]
  field_simp
  ring

/-- In the reconstructed Euclidean plane, use the full transverse
Maxwell projector before contracting both current insertions. -/
def projected (q : ThinCurrentPlane) (j : Fin 4 → ℂ) (i : Fin 4) :=
  j i - (q i : ℂ) * (∑ k,(q k : ℂ)*j k) / (‖q‖^2 : ℝ)

theorem closed_port {ι : Type*} [Fintype ι] (edges : ι → ThinCurrentSegment)
    (hc : thinCurrentClosed edges) :
    (∫⁻ q : ThinCurrentPlane, ENNReal.ofReal
      ((∑ i,(conj (thinCurrent edges q i)*projected q (thinCurrent edges q) i).re)/
        ‖q‖^2/(2*π)^4)) =
    ∫⁻ q : ThinCurrentPlane, ENNReal.ofReal (thinCurrentNormSq edges q / ‖q‖^2/(2*π)^4) := by
  apply lintegral_congr
  intro q
  have hm (a : ℂ) : (conj a*a).re=‖a‖^2 := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [projected,thinCurrent_transverse edges hc,mul_zero,zero_div,sub_zero,hm,thinCurrentNormSq]

/-- No rank condition on the full Hilbert space. D is allowed an
unbounded dense domain P and R is its shifted resolvent. -/
theorem mass_domain (P : Submodule ℂ E) (D : P →ₗ[ℂ] E) (R : E →ₗ[ℂ] P)
    (h : P) (sym : ∀ u v : P, inner ℂ (u:E) (D v)=inner ℂ (D u) (v:E))
    (res : ∀ u, x • (R u : E)+D (R u)=u)
    (inj : ∀ u : P, R (x • (u:E)+D u)=u) (hx : x≠0) :
    let S := P.subtype.comp R
    (massMatrix (h:E) (D h) S x z).det=1+z^2*inner ℂ (h:E) (D (R h)) := by
  intro S
  have comm : D (R h)=S (D h) := by
    have e := congrArg (P.subtype) (inj h)
    rw [map_add,map_smul,map_add,map_smul] at e
    exact add_left_cancel ((res h).trans e.symm)
  have t := congrArg (inner ℂ (h:E)) (res (D h))
  rw [inner_add_right,inner_smul_right,sym] at t
  change x * inner ℂ (h:E) (S (D h)) + inner ℂ (D h) (S (D h)) = _ at t
  rw [Matrix.det_fin_two,comm]
  change (1+z^2*inner ℂ (h:E) (D h)/x)*1 - z*inner ℂ (D h) (S (D h))*(z/x)=_
  rw [←t]
  field_simp
  ring
end Mass

/-- The second variation includes the direct contacts from both paths. -/
theorem phase_square (θ : ℝ) :
    iteratedDeriv 2 (fun e : ℝ => 2-2*cos (e*θ)) 0 / (2:ℝ) = θ^2 := by
  have h : deriv (fun e : ℝ => 2-2*cos (e*θ)) = fun e => 2*(sin (e*θ)*θ) := by
    funext e
    have hh := ((((hasDerivAt_id' e).mul_const θ).cos.const_mul 2).const_sub 2).deriv
    rw [hh]; ring
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,h,
    ((((hasDerivAt_id' (0:ℝ)).mul_const θ).sin.mul_const θ).const_mul 2).deriv]
  simp; ring

end UV.LocalLaws
