import UV.MagneticConversionRiesz
import UV.MagneticConversionCurrentBound

/-! The action on the vacuum of the source derivative at zero background, for each removal channel. Continuity in the physical norm gives a full vector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Λ:Type} [MeasurableSpace Λ] {η:Measure Λ}
local notation "N" => Lp ℂ 2 η
variable {F:Free μ} {B:Chart μ η} {K:Core F B}
  {α β:Type} [MeasurableSpace α] [MeasurableSpace β] {ν:Measure α} {σ:Measure β}
namespace ChannelSet
variable {j:Kind} (P:ChannelSet K .pair ν) (Y:ChannelSet K .light σ)
  [SFinite ν] [SFinite σ] [SecondCountableTopology (Lp ℂ 2 μ)]


omit [SFinite σ] in
theorem vector (A:ChannelSet K j ν) (i:Fin 3) {g:S→X} (a:Test B A.ratio g):
    ∃ J:X,∀ v∈K.D,⟪J,v⟫=pair g (fun c=>A.value i (F.U c v)):=by
  have p:=A.ok i
  apply current_vector K.D K.dense
  · intro v m w n
    have t:Integrable (fun c=>⟪g c,A.value i (F.U c v)⟫) volume:=
      (spatial_cs a.1 (p.packet_mem A.ratio m)).1
    have s:Integrable (fun c=>⟪g c,A.value i (F.U c w)⟫) volume:=
      (spatial_cs a.1 (p.packet_mem A.ratio n)).1
    rw [pair,pair,pair,←integral_add t s]
    apply integral_congr_ae;filter_upwards with c
    rw [map_add,value,p.add A.ratio (K.stable _ m _) (K.stable _ n _),inner_add_right];rfl
  · intro r v m
    rw [pair,pair,←integral_const_mul]
    apply integral_congr_ae;filter_upwards with c
    rw [map_smul,value,A.row.scale_row _ _ _ (K.stable _ m _),inner_smul_right];rfl
  exact p.current A.ratio a

variable (g:Fin 3→S→Lp ℂ 2 μ)

def Response (κ:ℝ) (v:X):= (κ:ℂ)*∑ i,pair (g i) (fun c=>P.together Y i (F.U c v))

theorem action (κ:ℝ)
    (a:∀ i,Test B P.ratio (g i)) (b:∀ i,Test B Y.ratio (g i)):
    ∃ J:X,∀ v∈K.D,⟪J,v⟫=P.Response Y g κ v:=by
  choose U m using fun i=>P.vector i (a i)
  choose V n using fun i=>Y.vector i (b i)
  refine ⟨(κ:ℂ) • ∑ i,(U i+V i),fun v h=>?_⟩
  rw [inner_smul_left,Complex.conj_ofReal,sum_inner,Response]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_add_left,m i _ h,n i _ h,pair,pair,pair]
  simp only [together,value,inner_add_right]
  rw [←integral_add (spatial_cs (a i).1 ((P.ok i).packet_mem P.ratio h)).1
      (spatial_cs (b i).1 ((Y.ok i).packet_mem Y.ratio h)).1]


end ChannelSet
end UV.Conversion
