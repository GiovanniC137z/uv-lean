import UV.HeatBulkInverse

/-! Propagate the deterministic absolute bound and the random-background control into every inverse at the physical radial parameter. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open Matrix FiniteHop
variable {I:Type}
variable [Fintype I] {P K L U:Table I}
variable [DecidableEq I]


def invert (A:ArrayField Ω I):ArrayField Ω I:=fun x t s=>inverseAt (A x t s) t
def Good (P:Table I) (A:ArrayField Ω I):Prop:=
  ∀ x t s,Skew (A x t s) ∧ Below (inverseAt (A x t s) t) P
variable {A B:ArrayField Ω I}
theorem Stable.inverse (h:Stable μ c K A) (g:Good P A)
    (p:NN P) (d:0≤c):Stable μ c (reserveTable P K) (invert A):=by
  obtain ⟨r,m,u⟩:=h.collect
  apply (random_inverse p m).stable
  filter_upwards [u] with x e
  intro t
  exact (e t).inverse (m.nn x) d (fun s=>(g x t s).1) t.property (fun s=>(g x t s).2)

omit [DecidableEq I] in
theorem Stable.triple (h:Stable μ c P A) (g:Stable μ c K B)
    {C:ArrayField Ω I} (l:Stable μ c L C):Stable μ c ((16:ℝ) • (P*K*L)) (A*B*C):=by
  have a:=(h.mul g).mul l
  rw [smul_mul_assoc,smul_smul,show (4:ℝ)*4=16 by norm_num] at a
  exact a
omit [DecidableEq I] in
theorem double_bound {Q:Table I} (k:NN K) (p:NN P) (l:NN L) (q:NN Q)
    (h:∀ i j,L i j^2≤K i j*Q i j) (i j:I):
    (L*P*L) i j≤(K*P*Q+Q*P*K) i j:=by
  let f:=fun T:Table I=>Matrix.of fun x y=>(T x y:ℂ)
  have g (T:Table I) (t:NN T) (x y:I):‖f T x y‖=T x y:=by
    simp only [f,Matrix.of_apply,Complex.norm_real,Real.norm_of_nonneg (t ..)]
  have v:Below (f P) P:=fun i j=>(g P p i j).le
  have a:=double_budget k q (A:=f L) (fun x y=>by rw [g L l];exact h ..) v i j
  have m (D E:Table I):f D*f E=f (D*E):=by
    ext x y
    simp only [f,Matrix.mul_apply,Matrix.of_apply,Complex.ofReal_sum,Complex.ofReal_mul]
  rwa [double,m,m,g _ ((l.mul p).mul l)] at a

end Fluctuation
end UV.HeatBulk
