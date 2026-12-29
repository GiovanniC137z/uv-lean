import UV.PhotonLimitLawConvergence

/-! A tested random distribution can be compared to L² representatives one test at a time. Characteristic convergence then promotes to weak convergence with common control. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]
variable [Module ℝ F] [TopologicalSpace F]


namespace State
variable {D:Law} {R:State D F} {X:F→D.H}

def Reads (R:State D F) (X:F→D.H):Prop:=
  ∀ f,(fun ω=>R.z ω f)=ᵐ[D.μ] ⇑(X f)
theorem Reads.char (r:R.Reads X) (f:F):R.char f=D.weyl (X f):=by
  apply integral_congr_ae
  filter_upwards [r f] with ω h
  change SlabPhoton.Vacuum.character (R.z ω f)=SlabPhoton.Vacuum.character (X f ω)
  rw [show R.z ω f=X f ω from h]

theorem Reads.add (r:R.Reads X) (f g:F):X (f+g)=X f+X g:=by
  apply Lp.ext
  filter_upwards [r (f+g),r f,r g,Lp.coeFn_add (X f) (X g)] with ω t u v w
  rw [←t,w,Pi.add_apply,←u,←v,map_add]

theorem Reads.smul (r:R.Reads X) (f:F) (c:ℝ):X (c • f)=c • X f:=by
  apply Lp.ext
  filter_upwards [r (c • f),r f,Lp.coeFn_smul c (X f)] with ω t u w
  rw [←t,w,Pi.smul_apply,←u,map_smul]

theorem order_limit [IsTopologicalAddGroup F] {A:ℕ→Law} {Y:∀ n,State (A n) F}
    {Z:∀ n,F→(A n).H} {p:Gauge F} {B:ℝ}
    (x:R.Reads X) (z:∀ n,(Y n).Reads (Z n)) (r:∀ n,(Y n).Controlled p B)
    (h:R.Controlled p B) (e:∀ f,Tendsto (fun n=>(A n).weyl (Z n f)) atTop (𝓝 (D.weyl (X f)))):
    Weak Y R:=by
  refine weak r h fun f=>?_
  rw [x.char]
  exact (e f).congr fun n=>((z n).char f).symm
end State

end Testing
end UV.PhotonLimit
