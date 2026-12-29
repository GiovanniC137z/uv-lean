import UV.OpticalEndpointLightPosition

/-! Add the magnetic cost of every other mode on its actual intersection domain. Two converging L² sequences admit a common almost-everywhere subsequence, so even an unbounded coefficient gives a closed graph. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}

structure Free (V:Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (P:Measure Ω) [IsProbabilityMeasure P] where
  J:V→L[ℂ] State P
  contract:∀ v,‖J v‖≤‖v‖
  inj:Function.Injective J
  total:DenseRange J
  comp:IsCompactOperator J
  unit:V
  ground:J unit=vacuum P
  A:V→V
  abs:∀ v,J (A v)=positive (J v)
  price:∀ v,‖A v‖≤‖v‖

structure Other (P:Measure Ω) where
  W:Ω→ℝ
  meas:Measurable W
  finite:MemLp W 2 P

namespace Free
variable [IsProbabilityMeasure P] (F:Free V P) (D:Other P)
abbrev Ambient (V:Type) (P:Measure Ω):=WithLp 2 (V × State P)

def graph:Submodule ℂ (Ambient V P) where
  carrier:={x|∀ᵐ w ∂P,x.ofLp.2 w=mult D.W (F.J x.ofLp.1) w}
  zero_mem':=by
    change ∀ᵐ w ∂P,(0:State P) w=mult D.W (F.J 0) w
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 P] with w h
    rw [h,mult,h,Pi.zero_apply,mul_zero]
  add_mem':=by
    intro x y h k
    change ∀ᵐ w ∂P,(x.ofLp.2+y.ofLp.2) w=mult D.W (F.J (x.ofLp.1+y.ofLp.1)) w
    rw [map_add]
    filter_upwards [h,k,Lp.coeFn_add x.ofLp.2 y.ofLp.2,
      Lp.coeFn_add (F.J x.ofLp.1) (F.J y.ofLp.1)] with w a b c e
    rw [c,Pi.add_apply,a,b,mult,mult,mult,e,Pi.add_apply,mul_add]
  smul_mem':=by
    intro c x h
    change ∀ᵐ w ∂P,(c • x.ofLp.2) w=mult D.W (F.J (c • x.ofLp.1)) w
    rw [map_smul]
    filter_upwards [h,Lp.coeFn_smul c x.ofLp.2,Lp.coeFn_smul c (F.J x.ofLp.1)] with w a b e
    rw [b,Pi.smul_apply,a,mult,mult,e,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem closed:IsClosed (F.graph D:Set (Ambient V P)):=by
  apply isSeqClosed_iff_isClosed.mp
  intro x y h p
  have a:Continuous (fun x:Ambient V P=>F.J x.ofLp.1):=
    F.J.continuous.comp (WithLp.prod_continuous_ofLp 2 _ _).fst
  have b:Continuous (fun x:Ambient V P=>x.ofLp.2):=(WithLp.prod_continuous_ofLp 2 _ _).snd
  obtain ⟨s,j,r⟩:=(tendstoInMeasure_of_tendsto_Lp ((a.tendsto y).comp p)).exists_seq_tendsto_ae
  obtain ⟨t,k,q⟩:=(tendstoInMeasure_of_tendsto_Lp
    (((b.tendsto y).comp p).comp j.tendsto_atTop)).exists_seq_tendsto_ae
  have u:∀ᵐ w ∂P,∀ i,(x i).ofLp.2 w=(D.W w:ℂ)*F.J (x i).ofLp.1 w:=ae_all_iff.mpr h
  change ∀ᵐ w ∂P,y.ofLp.2 w=mult D.W (F.J y.ofLp.1) w
  filter_upwards [u,q,r] with w e g l
  change Tendsto (fun i=>(x (s (t i))).ofLp.2 w) atTop (𝓝 (y.ofLp.2 w)) at g
  simp_rw [e] at g
  exact tendsto_nhds_unique g ((tendsto_const_nhds (x:=(D.W w:ℂ))).mul
    (l.comp k.tendsto_atTop))

instance complete [CompleteSpace V]:CompleteSpace (F.graph D):=(F.closed D).completeSpace_coe
end Free


end UV.RadialLight
