import UV.OpticalEndpointFormHamiltonian

/-! The perturbation lemma uses a diagonal form with bounded columns on tests. Only the relative form estimate is required of the interaction. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UniformSpace UniformSpace.Completion ContinuousLinearMap
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}


structure Pairing (q:D→D→ℂ):Prop where
  swap:∀ x y,conj (q y x)=q x y
  add:∀ x y z,q (x+y) z=q x z+q y z
  scale:∀ x y c,q (c • x) y=conj c*q x y

variable {b:D→D→ℂ}
theorem Pairing.plus (a:Pairing q) (p:Pairing b):Pairing (fun x y=>q x y+b x y):=by
  refine ⟨fun x y=>?_,fun x y z=>?_,fun x y c=>?_⟩
  · rw [map_add,a.swap,p.swap]
  · rw [a.add,p.add];ring
  rw [a.scale,p.scale,mul_add]
theorem Pairing.times (a:Pairing q) (s:ℝ):Pairing (fun x y=>(s:ℂ)*q x y):=by
  refine ⟨fun x y=>?_,fun x y z=>?_,fun x y c=>?_⟩
  · rw [map_mul,Complex.conj_ofReal,a.swap]
  · rw [a.add,mul_add]
  rw [a.scale,mul_left_comm]
theorem Pairing.pull (L:D→ₗ[ℂ] X):Pairing (fun x y=>⟪L x,L y⟫):=by
  refine ⟨fun x y=>inner_conj_symm ..,fun x y z=>?_,fun x y c=>?_⟩
  · rw [map_add,inner_add_left]
  rw [map_smul,inner_smul_left]

theorem Pairing.minus (a:Pairing q) (x y z:D):q (x-y) z=q x z-q y z:=by
  rw [sub_eq_add_neg,a.add,←neg_one_smul ℂ y,a.scale]
  simp [sub_eq_add_neg]

theorem Pairing.expand (a:Pairing q) (x y:D):
    (q (x-y) (x-y)).re=(q x x).re-2*(q x y).re+(q y y).re:=by
  have s: (q y x).re=(q x y).re:=by
    rw [←a.swap y x,Complex.conj_re]
  rw [a.minus,←a.swap x (x-y),←a.swap y (x-y),a.minus,a.minus]
  simp only [Complex.sub_re,Complex.conj_re,s]
  ring

def shifted (ι:D→ₗ[ℂ] X) (q b:D→D→ℂ) (s:ℝ) (x y:D):=q x y+b x y+(s:ℂ)*⟪ι x,ι y⟫

theorem shifted_re (s:ℝ) (x:D):
    (shifted ι q b s x x).re=(q x x).re+(b x x).re+s*‖ι x‖^2:=by
  rw [shifted,Complex.add_re,Complex.add_re,Complex.re_ofReal_mul,norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

end UV.WilsonForm
