import UV.OpticalEndpointFormEliminate

/-! Every ground vector at sufficiently small hopping is neutral. The complement has an explicit positive separation even if the radial minimum is degenerate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}
variable (s:M.E.detPower<2) {u:SpinFrame n} (h:unitFrame u)
variable {g t μ:ℝ}
  (r:Relative (entrance d n) (diag M d j e n) (hop M d e s h 1) t)
  (l:|g|<window (β d j) (threshold M) t)
  (c:Closed (entrance d n) (fieldQ M d j e s h g t))
  (f:Bottom (entrance d n) (fieldQ M d j e s h g t) μ)

def InSector (P:Finset (Signed n)→Prop) (v:Chart.Space (Hilbert (fibres n))):Prop:=
  ∀ i:fibres n,¬P i.1→∀ x:C ℂ,⟪entrance d n (place i x),v⟫=0

theorem off_proj {D:Type} [AddCommGroup D] [Module ℂ D]
    {q:D→D→ℂ} (u:Pairing q) (T:D→ₗ[ℂ] D) (i:∀ x,T (T x)=T x) (h:Preserves T q) (x:D):
    q (x-T x) x=q (x-T x) (x-T x):=by
  have e:T (x-T x)=0:=by rw [map_sub,i,sub_self]
  have b:=h (x-T x) x
  rw [e,(positive_tests u x).1] at b
  rw [←u.swap (x-T x) (x-T x),u.minus x (T x) (x-T x),map_sub,u.swap,u.swap,←b,sub_zero]

include r l f
theorem neutral_ground {y:c.Y} (m:Minimal c μ y):InSector d neutral (c.j y):=by
  have a:=ground_trial M d j e s h r l
  have R:=rel M d j e s h r l
  have p:=diagonal_p M d j e n
  let T:=zeroCharge n
  have i:∀ x,T (T x)=T x:=keep_twice _
  have J:Preserves T (fun x z=>⟪entrance d n x,entrance d n z⟫):=projected_inner d _
  have Q:Pairing (fieldQ M d j e s h g t):=⟨a.swap,a.add,a.scale⟩
  obtain ⟨x,w,_⟩:=near c a y
  obtain ⟨v,b,k⟩:=project_limit c p R T i J (sector_diag M d j e within_net) w
  have t' :Tendsto (fun j=>c.z (x j-T (x j))) atTop (𝓝 (y-v)):=by
    simp_rw [map_sub c.z];exact w.sub b
  have z:y-v=0:=by
    refine eliminate (x:=x) (z:=fun i=>x i-T (x i)) c a f m (lt_add_of_pos_right μ (half_pos (positive_threshold M)))
      (u:=fun _=>0) w t' (by dsimp only;rw [map_zero c.z];exact tendsto_const_nhds)
      (fun j=>off_proj (Pairing.pull (entrance d n)) T i J (x j)) ?_
    intro i'
    rw [(positive_tests Q _).2,Complex.zero_re,sub_zero,
      off_proj Q T i (charge_form M d j e s h g t)]
    have k':piece (vac n) (T (x i'))=piece (vac n) (x i'):=
      kept (sector neutral) (by simp [sector,vac,neutral,net]) _
    have ep:probe d n (x i'-T (x i'))=0:=by
      rw [probe,read,LinearMap.comp_apply,map_sub (piece _),k',sub_self,map_zero]
    have w':=compact_control M d j e s h r l c f (x i'-T (x i'))
    simpa only [ep,norm_zero,zero_pow (show (2:ℕ)≠0 by decide),mul_zero,add_zero,c.square] using w'
  intro i' h' u'
  have b':T (place i' u')=0:=single_lost (sector neutral) h' u'
  rw [sub_eq_zero.mp z,k,b',map_zero,inner_zero_left]

end Lowest

end UV.WilsonForm
