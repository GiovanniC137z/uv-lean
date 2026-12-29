import UV.MagneticConversionMix

/-! A spatial test in the ordinary vacuum sector may still excite the normal field. Polynomially controlled normal measurements are sufficient for the full current vector. -/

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

def Test (B:Chart μ η) (u:Ratio Λ) (g:S→X):Prop:=
  MemLp g 2 volume ∧ (∀ c,B.cut 0 (g c)=g c) ∧
  ∃ L:ℝ,0≤L ∧ ∀ n,size volume (fun c=>B.act (u.piece n) (g c))≤L*fee n

def pair (g f:S→X):=∫ c,⟪g c,f c⟫

theorem spatial_cs {g f:S→X} (a:MemLp g 2 volume) (m:MemLp f 2 volume):
    Integrable (fun c=>⟪g c,f c⟫) volume ∧ (∫ c,‖⟪g c,f c⟫‖)≤size volume g*size volume f:=by
  have p:Integrable (fun c=>‖g c‖*‖f c‖) volume:=a.norm.integrable_mul m.norm
  have b:Integrable (fun c=>⟪g c,f c⟫) volume:=
    p.mono' (a.1.inner m.1) (.of_forall fun _=>norm_inner_le_norm ..)
  exact ⟨b,(integral_mono b.norm p fun _=>norm_inner_le_norm ..).trans (size_cs a m)⟩

theorem size_back [SecondCountableTopology (Lp ℂ 2 μ)] (F:Free μ) {f:S→X} (a:Integrable f mom)
    (m:MemLp f 2 mom):
    MemLp (fun c=>F.U c (back f c)) 2 volume ∧ size volume (fun c=>F.U c (back f c))=size mom f:=by
  have b:=back_vector a m
  refine ⟨b.1.mono (F.U_path (back_cont a)).aestronglyMeasurable (.of_forall fun _=>by simp),?_⟩
  unfold size
  simp only [LinearIsometryEquiv.norm_map,b.2]


end UV.Conversion
