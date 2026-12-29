import UV.OpticalAngularVacuumBlock

/-! Equivalence of the completed form domains when the test energies agree after the two auxiliary shifts are undone. The two completions need not have the same carrier type. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] {ι:D→ₗ[ℂ] X} {q r:D→D→ℂ}
variable (c:Closed ι q) (d:Closed ι r) (s t:ℝ)

def EqualEnergy:Prop:=∀ x,‖c.z x‖^2-s*‖ι x‖^2=‖d.z x‖^2-t*‖ι x‖^2

variable (h:EqualEnergy c d s t)
include h

omit [CompleteSpace X] in
theorem reweight (x:D):‖d.z x‖^2=‖c.z x‖^2+(t-s)*‖ι x‖^2:=by
  linarith only [h x]

omit [CompleteSpace X] in
theorem polarize (x y:D):
    ⟪d.z x,d.z y⟫=⟪c.z x,c.z y⟫+((t-s:ℝ):ℂ)*⟪ι x,ι y⟫:=by
  have k (v:D):(‖d.z v‖:ℂ)^2=(‖c.z v‖:ℂ)^2+((t-s:ℝ):ℂ)*(‖ι v‖:ℂ)^2:=by
    rw [←Complex.ofReal_pow,reweight c d s t h,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_pow]
  simp only [inner_eq_sum_norm_sq_div_four (𝕜:=ℂ),←map_smul,←map_add,←map_sub,RCLike.ofReal_eq_complex_ofReal,k]
  ring

omit [CompleteSpace X] in
theorem in_both (v:c.Y):
    ∃ w:d.Y,d.j w=c.j v ∧
      ∀ x,⟪d.z x,w⟫=⟪c.z x,v⟫+((t-s:ℝ):ℂ)*⟪ι x,c.j v⟫:=by
  obtain ⟨y,r,g⟩:=mem_closure_iff_seq_limit.mp (c.dense v)
  choose x k using r
  have a:Tendsto (fun i=>c.z (x i)) atTop (𝓝 v):=by simp_rw [k];exact g
  have b:Tendsto (fun i=>ι (x i)) atTop (𝓝 (c.j v)):=by
    simpa only [Function.comp_def,c.test] using (c.j.continuous.tendsto v).comp a
  have f:CauchySeq (fun i=>d.z (x i)):=by
    have u:=a.cauchySeq
    have l:=b.cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at u l ⊢
    have p:=((u.pow 2).add ((l.pow 2).const_mul (t-s))).sqrt
    simp only [zero_pow (by decide:2≠0),mul_zero,add_zero,sqrt_zero] at p
    apply p.congr
    intro i
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,←map_sub,←map_sub,←map_sub,←reweight c d s t h,
      sqrt_sq (norm_nonneg _)]
  obtain ⟨w,l⟩:=cauchySeq_tendsto_of_complete f
  have m:Tendsto (fun i=>ι (x i)) atTop (𝓝 (d.j w)):=by
    simpa only [Function.comp_def,d.test] using (d.j.continuous.tendsto w).comp l
  refine ⟨w,tendsto_nhds_unique m b,fun z=>?_⟩
  refine tendsto_nhds_unique ((tendsto_const_nhds (x:=d.z z)).inner (𝕜:=ℂ) l) ?_
  refine (((tendsto_const_nhds (x:=c.z z)).inner (𝕜:=ℂ) a).add (((tendsto_const_nhds (x:=ι z)).inner (𝕜:=ℂ) b).const_mul
    ((t-s:ℝ):ℂ))).congr' ?_
  exact .of_forall fun i=>(polarize c d s t h z (x i)).symm

theorem graph_inclusion (u y:X) (p:c.graph s u y):d.graph t u y:=by
  obtain ⟨v,rfl,k⟩:=(c.graph_eq s u y).mp p
  obtain ⟨w,r,g⟩:=in_both c d s t h v
  refine (d.graph_eq _ _ _).mpr ⟨w,r,fun z=>?_⟩
  refine d.dense.induction_on z (isClosed_eq (continuous_id.inner continuous_const)
    (d.j.continuous.inner continuous_const)) ?_
  intro x
  rw [g,k,c.test,d.test,inner_add_right,inner_add_right,←Complex.coe_smul,←Complex.coe_smul,
    inner_smul_right,inner_smul_right,Complex.ofReal_sub]
  ring

theorem same_graph (u y:X):c.graph s u y ↔ d.graph t u y:=
  ⟨graph_inclusion c d s t h u y,graph_inclusion d c t s (fun x=>(h x).symm) u y⟩

end UV.WilsonForm.AngularVacuum
