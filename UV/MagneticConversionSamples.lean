import UV.MagneticConversionSpatial

/-! The bare annihilation map on the translation-stable common core, expressed in the frame of the center. The coupling is scaled before taking the closure so the zero-coupling domain has no remnant constraint. -/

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

structure Samples (F:Free μ) where
  D:Submodule ℂ X
  dense:Dense (D:Set X)
  stable:∀ v∈D,∀ c,F.U c v∈D
  free:∀ v∈D,∃ z,F.Root v z
  O:Fin 3→X→X
  add:∀ i u v,u∈D→v∈D→O i (u+v)=O i u+O i v
  smul:∀ i (r:ℂ) v,v∈D→O i (r • v)=r • O i v
  local_test:∀ i (u:ℕ→X) (w:X),(∀ n,u n∈D)→Tendsto u atTop (𝓝 0)→
    Tendsto (fun n=>O i (u n)) atTop (𝓝 w)→w=0
  packet:∀ i v,v∈D→MemLp (fun c=>O i (F.U c v)) 2 (volume:Measure S)

namespace Samples
variable (G:Samples F)
variable (b:ℂ)

def wave (i:Fin 3) (v:X) (c:S) := b • G.O i (F.U c v)

theorem sample (v:X) (m:v∈G.D):∃ w:A3,∀ i,⇑(w i)=ᵐ[volume] G.wave b i v:=by
  have r (i:Fin 3):MemLp (G.wave b i v) 2 volume:=(G.packet i v m).const_smul b
  exact ⟨WithLp.toLp 2 (fun i=>(r i).toLp _),fun i=>(r i).coeFn_toLp⟩

def raw : Submodule ℂ (X × A3) where
  carrier:={p|p.1∈G.D ∧ ∀ i,⇑(p.2 i)=ᵐ[volume] G.wave b i p.1}
  zero_mem':=by
    refine ⟨G.D.zero_mem,fun i=>?_⟩
    have z:G.O i 0=0:=by simpa using G.smul i (0:ℂ) 0 G.D.zero_mem
    change ⇑(0:Z)=ᵐ[volume] G.wave b i 0
    filter_upwards [Lp.coeFn_zero X 2 (volume:Measure S)] with x hx
    rw [hx,Pi.zero_apply,wave,map_zero,z,smul_zero]
  add_mem':=by
    rintro ⟨u,v⟩ ⟨x,y⟩ ⟨h,k⟩ ⟨p,q⟩
    refine ⟨G.D.add_mem h p,fun i=>?_⟩
    change ⇑(v i+y i)=ᵐ[volume] G.wave b i (u+x)
    filter_upwards [k i,q i,Lp.coeFn_add (v i) (y i)] with c m n e
    change v i c=G.wave b i u c at m
    change y i c=G.wave b i x c at n
    rw [e,Pi.add_apply,m,n]
    simp only [wave,map_add,G.add i _ _ (G.stable _ h _) (G.stable _ p _),smul_add]
  smul_mem':=by
    rintro r ⟨u,v⟩ ⟨h,k⟩
    refine ⟨G.D.smul_mem r h,fun i=>?_⟩
    change ⇑(r • v i)=ᵐ[volume] G.wave b i (r • u)
    filter_upwards [k i,Lp.coeFn_smul r (v i)] with c m e
    change v i c=G.wave b i u c at m
    rw [e,Pi.smul_apply,m]
    simp only [wave,map_smul,G.smul i _ _ (G.stable _ h _),smul_comm r b]

end Samples
end UV.Conversion
