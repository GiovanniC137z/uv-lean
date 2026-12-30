import UV.BallOverlapJets

noncomputable section
namespace UV.BallOverlap
open Set Metric Real MeasureTheory Filter
open scoped Topology


theorem chain {α : ℝ} (ha : 0≤α) (d V : ℝ) :
    deriv^[4] (fun t => V*normalBallCosine α (d*sinh t)) 0 =
      V*(d^4*fourth α 0 + 4*d^2*normalBallCosineCurvature α 0) := by
  let u := fun t => d*sinh t
  let v := fun t => d*cosh t
  let f := fun t => normalBallCosineSlope α (u t)
  let g := fun t => normalBallCosineCurvature α (u t)
  let h := fun t => third α (u t)
  have U (t) : HasDerivAt u (v t) t := (hasDerivAt_sinh t).const_mul d
  have W (t) : HasDerivAt v (u t) t := (hasDerivAt_cosh t).const_mul d
  have F (t) : HasDerivAt f (g t*v t) t := (normal_ball_cosine_derivatives ha (u t)).2.comp t (U t)
  have G (t) : HasDerivAt g (h t*v t) t := (jets ha (u t)).1.comp t (U t)
  have H (t) : HasDerivAt h (fourth α (u t)*v t) t := (jets ha (u t)).2.comp t (U t)
  have a : deriv (fun t => V*normalBallCosine α (d*sinh t)) = fun t => V*(f t*v t) :=
    funext fun t => (((normal_ball_cosine_derivatives ha (u t)).1.comp t (U t)).const_mul V).deriv
  have b : deriv (fun t => V*(f t*v t)) = fun t => V*(g t*v t*v t+f t*u t) :=
    funext fun t => (((F t).mul (W t)).const_mul V).deriv
  have c : deriv (fun t => V*(g t*v t*v t+f t*u t)) =
      fun t => V*((h t*v t*v t+g t*u t)*v t+g t*v t*u t+(g t*v t*u t+f t*v t)) :=
    funext fun t => (((((G t).mul (W t)).mul (W t)).add ((F t).mul (U t))).const_mul V).deriv
  have r := ((((((H 0).mul (W 0)).mul (W 0)).add ((G 0).mul (U 0))).mul (W 0)).add
    (((G 0).mul (W 0)).mul (U 0))).add ((((G 0).mul (W 0)).mul (U 0)).add ((F 0).mul (W 0)))
  change deriv (deriv (deriv (deriv (fun t => V*normalBallCosine α (d*sinh t))))) 0=_
  rw [a,b,c]
  apply (r.const_mul V).deriv.trans
  simp [f,g,h,u,v]
  left
  ring

end UV.BallOverlap
