import UV.PhotonLimitChord

/-! Fixed increments of the logarithm have limits at positive infinity. Neither an eigenvector at the spectral edge nor uniqueness of the limiting state is needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Growth
variable {f:ℝ→ℝ} {C:ℝ} (h:Growth f C)
include h

theorem inc_mono {a x y:ℝ} (p:0≤a) (u:0≤x) (l:x≤y):
    f (x+a)-f x≤f (y+a)-f y:=by
  by_cases e:x=y+a
  · have t:x=y:=by linarith
    rw [t]
  apply le_of_mul_le_mul_left _ (show 0<y+a-x from sub_pos.mpr (lt_of_le_of_ne (by linarith) e))
  linarith only [h.chord u (show x≤x+a by linarith) (show x+a≤y+a by linarith),
    h.chord u l (show y≤y+a by linarith)]

theorem inc_bound {x a:ℝ} (u:0≤x) (p:0≤a):
    f (x+a)-f x≤C*a:=by
  by_contra! e
  have b:0<f (x+a)-f x-C*a:=sub_pos.mpr e
  obtain ⟨t,z⟩:=exists_gt (max a ((a*(C*(1+x)-f x))/(f (x+a)-f x-C*a)))
  have k:=(div_lt_iff₀ b).mp ((le_max_right ..).trans_lt z)
  have m:=h.chord u (show x≤x+a by linarith)
    (show x+a≤x+t by linarith [(le_max_left ..).trans_lt z])
  have w:=mul_le_mul_of_nonneg_left (h.upper (x+t) (by linarith [(le_max_left ..).trans_lt z])) p
  linarith only [k,m,w]

theorem inc_nonneg {a:ℝ} (p:0≤a):
    ∃ b,Tendsto (fun x=>f (x+a)-f x) atTop (𝓝 b):=by
  let g:=fun x:ℝ=>f (max x 0+a)-f (max x 0)
  have m:Monotone g:=fun x y l=>h.inc_mono p (le_max_right ..) (max_le_max_right _ l)
  have b:BddAbove (range g):=⟨C*a,by rintro _ ⟨x,rfl⟩;exact h.inc_bound (le_max_right ..) p⟩
  refine ⟨_,(tendsto_atTop_ciSup m b).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x q
  simp [g,max_eq_left q]

theorem inc (a:ℝ):∃ b,Tendsto (fun x=>f (x+a)-f x) atTop (𝓝 b):=by
  rcases le_total 0 a with p|p
  · exact h.inc_nonneg p
  obtain ⟨b,t⟩:=h.inc_nonneg (neg_nonneg.mpr p)
  refine ⟨-b,?_⟩
  simpa only [Function.comp_def,add_neg_cancel_right,neg_sub] using
    (t.comp (tendsto_atTop_add_const_right atTop a tendsto_id)).neg

end Growth
end UV.PhotonLimit
