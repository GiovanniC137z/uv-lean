import UV.VariationFinishRoot
import UV.VariationFinishFinite

/-! Matrix elements on the common differentiable domain. A and B=A−M
need only have values on the displayed trajectories. The functions
below may be extended arbitrarily elsewhere. In particular no operator
norm derivative of an unbounded generator in time is taken. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexInnerProductSpace
namespace UV.VariationFinish
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- x(t)=exp(−tA)u, y(t)=exp(−tA)v. V=δA, Q=δL.
The endpoint and integrability clauses are the explicit continuum
domain requirements. The Sylvester relation is tested as a form. -/
theorem weak_sylvester (A V Q : H → H) (x y : ℝ → H)
    (hy : ∀ t > 0, HasDerivAt y (-A (y t)) t)
    (hx : ∀ t > 0, HasDerivAt (fun s => V (x s)) (-V (A (x t))) t)
    (hs : ∀ t > 0, ⟪A (y t), V (x t)⟫ + ⟪y t,V (A (x t))⟫ = ⟪y t,Q (x t)⟫)
    (h0 : ContinuousWithinAt (fun t => ⟪y t,V (x t)⟫) (Ici 0) 0)
    (hi : IntegrableOn (fun t => ⟪y t,Q (x t)⟫) (Ioi 0))
    (ht : Tendsto (fun t => ⟪y t,V (x t)⟫) atTop (𝓝 0)) :
    ⟪y 0,V (x 0)⟫ = ∫ t in Ioi (0:ℝ), ⟪y t,Q (x t)⟫ := by
  have hd (t : ℝ) (h : t ∈ Ioi (0:ℝ)) :
      HasDerivAt (fun s => ⟪y s,V (x s)⟫) (-⟪y t,Q (x t)⟫) t := by
    convert (hy t h).inner ℂ (hx t h) using 1
    rw [inner_neg_left,inner_neg_right,←hs t h]
    abel
  have he := integral_Ioi_of_hasDerivAt_of_tendsto h0 hd hi.neg ht
  simpa only [integral_neg,zero_sub,neg_inj] using he.symm

/-- x(t)=P(t)u, y(t)=P(t)v and z(t)=δP(t)u.
The equation for z is the product rule applied to ∂t P=−BP on
the common domain. Symmetry of B cancels both generator terms. -/
theorem weak_duhamel (B V : H → H) (x y z : ℝ → H) {r : ℝ} (hr : 0 ≤ r)
    (hy : ∀ t > 0, HasDerivAt y (-B (y t)) t)
    (hz : ∀ t > 0, HasDerivAt z (-B (z t) - V (x t)) t)
    (hs : ∀ t ∈ Ioo 0 r, ⟪B (y (r-t)),z t⟫ = ⟪y (r-t), B (z t)⟫)
    (h0 : z 0 = 0)
    (hc : ContinuousOn (fun t => ⟪y (r-t),z t⟫) (Icc 0 r))
    (hi : IntervalIntegrable (fun t => ⟪y (r-t),V (x t)⟫) volume 0 r) :
    ⟪y 0,z r⟫ = -(∫ t in (0:ℝ)..r, ⟪y (r-t),V (x t)⟫) := by
  have hd (t : ℝ) (h : t ∈ Ioo 0 r) :
      HasDerivAt (fun s => ⟪y (r-s),z s⟫) (-⟪y (r-t),V (x t)⟫) t := by
    have h₁ : HasDerivAt (fun s => y (r-s)) (B (y (r-t))) t := by
      simpa only [Function.comp_def,neg_one_smul,neg_neg] using
        (hy _ (sub_pos.mpr h.2)).scomp t ((hasDerivAt_id' t).const_sub r)
    convert h₁.inner ℂ (hz t h.1) using 1
    rw [inner_sub_right,inner_neg_right,hs t h]
    abel
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hc hd hi.neg
  simpa only [intervalIntegral.integral_neg,sub_self,h0,inner_zero_right,sub_zero] using he.symm

end UV.VariationFinish
