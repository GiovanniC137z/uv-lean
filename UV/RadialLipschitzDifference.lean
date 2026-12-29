import UV.RadialLipschitzSmooth

/-! Differences of smooth weights measure distances in the completed form using only the eigenvector and the two scalar multipliers. There is no uniform convergence hypothesis on the slopes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.Decay.Localization

set_option maxHeartbeats 1300000

open Band
open scoped NNReal
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S} {n b:Form V} {d:Chart} {s:ℝ}
variable (p:Regular π₀ n) (q:Fibre b)
  (h:Relative (d.lift π₀) (d.diagonal π₀ n) (d.potential b) s)
  (c:Closed (d.lift π₀) (Yform d π₀ n b s))

variable (W T:Weight)

def gap :Weight where
  w:=W.w-T.w
  c:=W.c.sub T.c
  D:=W.D+T.D
  nn:=add_nonneg W.nn T.nn
  value r a:=(abs_sub ..).trans (add_le_add (W.value r a) (T.value r a))
  slope r a:=by
    rw [((W.dw a).sub (T.dw a)).deriv]
    exact (abs_sub ..).trans (add_le_add (W.slope r a) (T.slope r a))

theorem gap_value (u:Chart.Space S):
    (bounded (gap W T)).act u=(bounded W).act u-(bounded T).act u:=by
  apply Lp.ext
  filter_upwards [(bounded (gap W T)).rep u,(bounded W).rep u,(bounded T).rep u,
    Lp.coeFn_sub ((bounded W).act u) ((bounded T).act u)] with r x y z t
  rw [x,t,Pi.sub_apply,y,z]
  exact sub_smul (W.w r) (T.w r) (u r)

theorem gap_deriv (u:Chart.Space S):
    (bounded_deriv (gap W T)).act u=(bounded_deriv W).act u-(bounded_deriv T).act u:=by
  apply Lp.ext
  filter_upwards [(bounded_deriv (gap W T)).rep u,(bounded_deriv W).rep u,(bounded_deriv T).rep u,
    Lp.coeFn_sub ((bounded_deriv W).act u) ((bounded_deriv T).act u),radial_ae] with r x y z t a
  have m:deriv (gap W T).w r=deriv W.w r-deriv T.w r:=((W.dw a).sub (T.dw a)).deriv
  rw [x,t,Pi.sub_apply,y,z,m,sub_smul]

variable [CompleteSpace S]
include p q h in
theorem distance (tr:Trial (d.lift π₀) (Yform d π₀ n b s))
    {u:Chart.Space S} {E:ℝ} (eig:c.graph s u (E • u)) {x y:c.Y}
    (a:c.j x=(bounded W).act u) (r:c.j y=(bounded T).act u):
    dist x y^2=(E+s)*dist ((bounded W).act u) ((bounded T).act u)^2+
      dist ((bounded_deriv W).act u) ((bounded_deriv T).act u)^2:=by
  obtain ⟨v,l,g⟩:=smooth p q h c (gap W T) eig
  have e:x-y=v:=c.one tr (by rw [map_sub,a,r,l,gap_value])
  rw [l,gap_value,gap_deriv] at g
  rw [dist_eq_norm,e,g,dist_eq_norm,dist_eq_norm]


end UV.WilsonForm.Decay.Localization
