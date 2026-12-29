import UV.PhotonLimitLinear

/-! One true subsequence for the entire separable test space. A prescribed set of countably many readouts also retains the same tail bounds for the second volume limit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton TopologicalSpace
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D:ℕ→Law} {P:Law} {B:Type} [AddCommGroup B] [Module ℝ B] {C:Chart D P B}
  {u:∀ n,(D n).H} {x y:P.H} {δ:ℝ}


omit [NormedSpace ℝ E] in
theorem choose_dense [SeparableSpace E] (a:ℕ→E):
    ∃ u:ℕ→E,DenseRange u ∧ ∀ i,∃ j,u j=a i:=by
  obtain ⟨d,h⟩:=exists_dense_seq E
  let u (n:ℕ):=if n%2=0 then d (n/2) else a (n/2)
  have g:range d⊆range u:=by
    rintro _ ⟨i,rfl⟩
    exact ⟨2*i,by simp [u]⟩
  refine ⟨u,fun y=>closure_mono g (h y),fun i=>⟨2*i+1,?_⟩⟩
  simp only [u,show (2*i+1)%2≠0 by omega,if_false,show (2*i+1)/2=i by omega]

def allowance (δ s:ℝ):=√(risk δ s)

theorem allowance_pos (δ s:ℝ):0≤allowance δ s:=Real.sqrt_nonneg _

theorem linear_extract [SeparableSpace E] (D:ℕ→Law) (f:∀ n,E→ₗ[ℝ] (D n).H)
    (h:∀ n,Maxwell (D n) δ (f n)) (p:∀ n v,Controlled (D n) (f n v) (risk δ (‖v‖^2)))
    (e:δ<1) (a:ℕ→E):
    ∃ r:ℕ→ℕ,StrictMono r ∧ ∃ P:Law,∃ C:Chart (D ∘ r) P Basis,∃ x:E→L[ℝ] P.H,
      (∀ i,C.Match (fun n=>f (r n) i) (x i)) ∧ Maxwell P δ x ∧
      ∀ i,Tail P (x (a i)) (allowance δ (‖a i‖^2)):=by
  obtain ⟨b,t,s⟩:=choose_dense a
  have g (n i):Tail (D n) (f n (b i)) (allowance δ (‖b i‖^2)):=
    (p n _).tail (allowance_pos ..) (by rw [allowance,Real.sq_sqrt (by unfold risk;positivity)])
  have d (z:E) (ε:ℝ) (l:0<ε):∃ i,∀ n,dist (f n z) (f n (b i))≤ε:=by
    have y:=slope_pos e
    obtain ⟨i,q⟩:=Metric.denseRange_iff.mp t z (ε/slope δ) (by positivity)
    exact ⟨i,fun n=>((h n).dist e z (b i)).trans
      (by rw [mul_comm];exact ((lt_div_iff₀ y).mp q).le)⟩
  obtain ⟨r,y,P,C,u,v,j⟩:=extract D (fun n=>f n) b _ g d
  obtain ⟨G,q,w⟩:=linear_limit (D:=D ∘ r) (f:=fun n=>f (r n)) (fun n=>h (r n)) e v
  refine ⟨r,y,P,C,G,q,w,fun i=>?_⟩
  obtain ⟨k,o⟩:=s i
  rw [←o,(q _).unique (v _)]
  exact j k


end UV.PhotonLimit
