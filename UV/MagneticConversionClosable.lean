import UV.MagneticConversionSamples

/-! Closable in spatial L² via almost-everywhere convergent subsequences and a dense set of local adjoint tests. The proof includes a zero coupling. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
local notation "Z" => Lp X 2 (volume:Measure S)
local notation "A3" => PiLp 2 (fun _:Fin 3=>Z)
variable {F:Free μ}
namespace Samples
variable (G:Samples F)
variable (b:ℂ)


theorem closable (w:A3) (h:((0:X),w)∈(G.raw b).topologicalClosure): w=0:=by
  obtain ⟨u,r,l⟩:=mem_closure_iff_seq_limit.mp (show ((0:X),w)∈closure ((G.raw b):Set (X × A3)) from h)
  apply PiLp.ext;intro i
  have q:Tendsto (fun n=>(u n).2 i) atTop (𝓝 (w i)):=
    ((PiLp.continuous_apply 2 _ i).tendsto w).comp (continuous_snd.continuousAt.tendsto.comp l)
  obtain ⟨s,p,t⟩:=(tendstoInMeasure_of_tendsto_Lp q).exists_seq_tendsto_ae
  have a:∀ᵐ x ∂(volume:Measure S),∀ n,(u n).2 i x=G.wave b i (u n).1 x:=
    ae_all_iff.mpr (fun n=>(r n).2 i)
  change w i=(0:Z)
  apply Lp.ext
  filter_upwards [a,t,Lp.coeFn_zero X 2 (volume:Measure S)] with x k g z
  rw [z,Pi.zero_apply]
  have m n: F.U x (u (s n)).1∈G.D:=G.stable _ (r (s n)).1 x
  apply G.local_test i (fun n=>b • F.U x (u (s n)).1) (w i x) (fun n=>G.D.smul_mem b (m n))
  · have j:Tendsto (fun n=>(u (s n)).1) atTop (𝓝 (0:X)):=(continuous_fst.continuousAt.tendsto.comp l).comp p.tendsto_atTop
    simpa only [Function.comp_def,map_zero,smul_zero] using
      (((F.U x).continuous.tendsto 0).comp j).const_smul b
  change Tendsto (fun n=>(u (s n)).2 i x) atTop (𝓝 (w i x)) at g
  simp_rw [k,wave] at g
  simp_rw [G.smul _ _ _ (m _)]
  exact g

theorem act {u:X} {v:A3} (h:(u,v)∈G.raw b) (c:S):
    (F.U c u,push c v)∈G.raw b:=by
  refine ⟨G.stable _ h.1 c,fun i=>?_⟩
  filter_upwards [push_ae c v i,(measurePreserving_add_right volume c).quasiMeasurePreserving.ae (h.2 i)]
    with x a k
  change v i (x+c)=G.wave b i u (x+c) at k
  change push c v i x=G.wave b i (F.U c u) x
  rw [a,k,wave,wave,F.U_add]

theorem extend {u:X} {v:A3} (h:(u,v)∈(G.raw b).topologicalClosure) (c:S):
    (F.U c u,push c v)∈(G.raw b).topologicalClosure:=by
  let f (p:X × A3):=(F.U c p.1,push c p.2)
  have g:Continuous f:=by unfold f;fun_prop
  have m:MapsTo f ((G.raw b):Set (X × A3)) ((G.raw b):Set (X × A3)):=by
    rintro ⟨a,q⟩ k
    exact G.act b k c
  exact m.closure g h


end Samples
end UV.Conversion
