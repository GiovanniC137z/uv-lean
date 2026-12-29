import UV.PhotonLimitAerial

/-! Modewise orthogonal rotations of the two real quadratures, with their full transpose law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Space
variable {R:ℝ} (hr:0<R) (y:Spatial) {n:ℕ}

def component (K:ℂ) (x:Bool→ℝ) (b:Bool):ℝ:=
  if b then K.re*x true-K.im*x false else K.im*x true+K.re*x false

theorem dual (K:ℂ) (x y:Bool→ℝ):
    ∑ b,component K x b*y b=∑ b,x b*component (conj K) y b:=by
  simp [component]
  ring

theorem exact_pair (K:ℂ) (p:‖K‖=1) (x:Bool→ℝ):
    ∑ b,component K x b^2=∑ b,(x b)^2:=by
  have a:K.re*K.re+K.im*K.im=1:=by
    rw [←Complex.normSq_apply,←Complex.sq_norm,p,one_pow]
  simp [component]
  linear_combination (x true^2+x false^2)*a

def rotate (K:Mode→ℂ) (u:Sample) (i:Key):ℝ:=
  component (K i.1) (fun b=>u (i.1,(b,i.2.1.2),i.2.2)) i.2.1.1

theorem rotate_m (K:Mode→ℂ):Measurable (rotate K):=by
  apply measurable_pi_lambda
  intro i
  unfold rotate component
  split_ifs <;> fun_prop

theorem rotate_add (K:Mode→ℂ) (u v:Sample):rotate K (u+v)=rotate K u+rotate K v:=by
  ext i
  simp only [rotate,component,Pi.add_apply]
  split <;> ring

theorem rotate_smul (K:Mode→ℂ) (u:Sample) (y:ℝ):rotate K (y • u)=y • rotate K u:=by
  ext i
  simp only [rotate,component,Pi.smul_apply,smul_eq_mul]
  split <;> ring

end Space
end UV.PhotonLimit
