import UV.LocalNormalVarianceBound
import UV.MagneticConversionGaussian

/-! Conditional standard Gaussians at a measured depth. The product proof only uses independence between the two free fields. It imposes no independence between different spatial samples of either one. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
open ProbabilityTheory
local notation "Ga" => (gaussianReal 0 1)
variable {Ω:Type} [MeasurableSpace Ω] {η:Measure Ω}

structure Probe (χ:S→Ω→ℝ) (η:Measure Ω) where
  mass:ℝ
  positive:0<mass
  read:S→ℝ→Ω→ℝ
  measurable:Measurable (fun z:S × ℝ × Ω=>read z.1 z.2.1 z.2.2)
  independent:∀ x:S,∀ w:ℝ→ℝ,Measurable w→(∀ t,0<w t)→
    MeasurePreserving (fun o=>(χ x o,read x (w (χ x o)) o)) η ((Ga).prod Ga)

def independent {Λ:Type} [MeasurableSpace Λ] {ν:Measure Λ} [SFinite η] [SFinite ν]
    {m:ℝ} (p:0<m) (χ:S→Ω→ℝ) (g:∀ x,MeasurePreserving (χ x) η Ga)
    (φ:S→ℝ→Λ→ℝ) (e:Measurable (fun z:S × ℝ × Λ=>φ z.1 z.2.1 z.2.2))
    (h:∀ x a,0<a→MeasurePreserving (φ x a) ν Ga):
    Probe (fun x o=>χ x o.1) (η.prod ν) where
  mass:=m
  positive:=p
  read:=fun x t o=>φ x t o.2
  measurable:=e.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  independent:=by
    intro x w b r
    exact (g x).skew_product (g:=fun o=>φ x (w (χ x o)))
      (e.comp (measurable_const.prodMk
       ((b.comp ((g x).measurable.comp measurable_fst)).prodMk measurable_snd)))
      (ae_of_all _ fun _=>(h x _ (r _)).map_eq)


end UV.LocalNormal
