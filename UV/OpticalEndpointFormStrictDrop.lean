import UV.OpticalEndpointFormLowered
import UV.OpticalEndpointFormTransition

/-! At a nonzero hopping amplitude equality with the bare bottom would force a normalized radial vector to be orthogonal to every probe of the strictly positive Gaussian-averaged transition. This rules out equality without assuming analytic eigenvectors. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ)
variable (s:M.E.detPower<2)
variable {g t μ:ℝ}
  (r:Relative (entrance d 1) (diag M d j e 1) (hop M d e s one_unit 1) t)
  (l:|g|<window (β d j) (threshold M) t)
  (c:Closed (entrance d 1) (fieldQ M d j e s one_unit g t))
  (f:Bottom (entrance d 1) (fieldQ M d j e s one_unit g t) μ)

include r l c f
theorem strict_drop (b:M.E.b=0) (z:g≠0):μ<β d j+t:=by
  have a:=ground_trial M d j e s one_unit r l
  refine (upper M d j e s one_unit f).lt_of_ne ?_
  intro equality
  obtain ⟨x,n,h⟩:=(reference d j).2.seq
  let v:=fun i=>place (vac 1) (x i)
  have norm:∀ i,‖entrance d 1 (v i)‖=1:=fun i=>(slot_norm d _ _).trans (n i)
  have q:Tendsto (fun i=>(fieldQ M d j e s one_unit g t (v i) (v i)).re) atTop (𝓝 μ):=by
    rw [equality]
    simp only [v,blank_size,n,one_pow,mul_one]
    exact h.add_const _
  obtain ⟨k,_,y,tend,m⟩:=tight_seq c (compact_states M d j e s one_unit r l c f) norm q
  have name:Tendsto (fun i=>entrance d 1 (v (k i))) atTop (𝓝 (c.j y)):=by
    simpa only [Function.comp_def,c.test] using (c.j.continuous.tendsto _).comp tend
  obtain ⟨p,u,hp⟩:=vacuum_limit d (x:=fun i=>x (k i)) (fun i=>n _) (c.j y) name
  have w:p=0:=by
    refine detects (signature (turn M 1) d e s) (nonvanishing (turn M 1) d e s b rfl) p ?_
    intro φ aφ
    have l₁:=orth_test c a f m tend (place bright (testReal aφ))
      (fun i=>dark d (x (k i)) _)
    simp only [v,transition] at l₁
    have l₂:Tendsto (fun i=>(g:ℂ)*⟪viewer (signature (turn M 1) d e s) aφ,rad d (x (k i))⟫) atTop
        (𝓝 ((g:ℂ)*⟪viewer (signature (turn M 1) d e s) aφ,p⟫)):=
      (tendsto_const_nhds.inner u).const_mul _
    exact (mul_eq_zero.mp (tendsto_nhds_unique l₂ l₁)).resolve_left (Complex.ofReal_ne_zero.mpr z)
  rw [w,norm_zero] at hp
  exact zero_ne_one hp

end Lowest

end UV.WilsonForm
