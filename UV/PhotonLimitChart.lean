import UV.PhotonLimitTrack

/-! Uniform mean-square approximation by a common linear family. All matched observables have simultaneous convergence of moments and characteristic functions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory


structure Chart (D:ℕ→Law) (P:Law) (B:Type) [AddCommGroup B] [Module ℝ B] where
  source:∀ n,B→ₗ[ℝ] (D n).H
  target:B→ₗ[ℝ] P.H
  converge:∀ b:B,Tracks (D:=D) (fun n=>source n b) (target b)

variable {D:ℕ→Law} {P:Law} {B:Type} [AddCommGroup B] [Module ℝ B]
  {u v:∀ n,(D n).H} {x y:P.H}
namespace Chart
variable (C:Chart D P B)


def Covered (u:∀ n,(D n).H):Prop:=
  ∀ ε:ℝ,0<ε→∃ b:B,∀ n,dist (u n) (C.source n b)≤ε

def Match (u:∀ n,(D n).H) (x:P.H):Prop:=
  ∀ ε:ℝ,0<ε→∃ b:B,(∀ n,dist (u n) (C.source n b)≤ε) ∧ dist x (C.target b)≤ε

theorem basic (b:B):C.Match (fun n=>C.source n b) (C.target b):=by
  intro ε e
  exact ⟨b,fun n=>by simpa using e.le,by simpa using e.le⟩

variable {C}
theorem Match.tracks (h:C.Match u x):Tracks u x:=by
  apply by_approximation
  intro ε p
  obtain ⟨b,q,r⟩:=h ε p
  exact ⟨_,_,C.converge b,q,r⟩

theorem Match.covers (h:C.Match u x):C.Covered u:=fun ε e=>
  (h ε e).imp fun _ t=>t.1

theorem Match.add (h:C.Match u x) (g:C.Match v y):
    C.Match (fun n=>u n+v n) (x+y):=by
  intro ε e
  obtain ⟨b,q,r⟩:=h (ε/2) (by linarith)
  obtain ⟨c,s,t⟩:=g (ε/2) (by linarith)
  refine ⟨b+c,fun i=>?_,?_⟩
  · rw [map_add];exact (dist_add_add_le ..).trans (by linarith [q i,s i])
  rw [map_add];exact (dist_add_add_le ..).trans (by linarith)

theorem Match.smul (h:C.Match u x) (a:ℝ):
    C.Match (fun n=>a • u n) (a • x):=by
  intro ε e
  obtain ⟨b,q,r⟩:=h (ε/(1+‖a‖)) (by positivity)
  have l {s:ℝ} (p:s≤ε/(1+‖a‖)) (z:0≤s):‖a‖*s≤ε:=by
    linarith [(le_div_iff₀ (by positivity : 0<1+‖a‖)).mp p]
  refine ⟨a • b,fun i=>?_,?_⟩
  · rw [map_smul,dist_smul₀];exact l (q i) dist_nonneg
  rw [map_smul,dist_smul₀];exact l r dist_nonneg

theorem Match.sub (h:C.Match u x) (g:C.Match v y):
    C.Match (fun n=>u n-v n) (x-y):=by
  simpa only [neg_smul,one_smul,sub_eq_add_neg] using h.add (g.smul (-1))

theorem Match.distance (h:C.Match u x) (g:C.Match v y):
    Tendsto (fun n=>dist (u n) (v n)) atTop (𝓝 (dist x y)):=
  transfer (h.sub g).tracks

end Chart


end UV.PhotonLimit
