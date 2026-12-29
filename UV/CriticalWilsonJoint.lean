import UV.CriticalWilsonMixed
import UV.CriticalWilsonOrdinary

/-! Joint continuity of source and charge variations follows by two dominated limits. The outer estimate is uniform on bounded sets of L² insertions, so it does not require a samplewise supremum over charges. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
local notation "μ" => commonGaussian 4
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)
variable {A:(Sample→ℝ)→Prop} {J K:(I→ℝ)→Sample→ℂ}
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (G:Ground) (h:Variation A J)
local notation "ν" => (volume:Measure DepthPoint)

include h

theorem joint_avg (n:ℕ) (t:DepthPoint):
    Continuous (fun p:E×ℝ=>iteratedDeriv n (B.avg v w (J p.1) t) p.2):=by
  simp_rw [fun p=>(B.avg_orders v w (h.insert p) t).2]
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨U,m,d⟩:=h.cap a.1
  obtain ⟨_,g,r⟩:=(B.readouts zero_lt_one).choose_spec t
  obtain ⟨f,i,b⟩:=weighted_majorant (B.fixed_jets v w r) (J:=fun X=>(U X:ℂ))
    (P:=μ) (fun k=>(g.weight m.insert k).1) n
  apply continuousAt_of_dominated (F:=fun (p:E×ℝ)=>B.priced v w (J p.1) n t p.2)
    (bound:=f) (.of_forall fun p=>(B.priced_int v w (h.insert p.1) n t p.2).aestronglyMeasurable)
    _ i
  · refine .of_forall fun X=>?_
    exact (((diff_at_order (B.raw_smooth v w t X) n a.2).continuousAt.comp continuousAt_snd).mul
      ((h.smooth X).continuous.continuousAt.comp continuousAt_fst))
  filter_upwards [continuousAt_fst (p:=a) (Metric.ball_mem_nhds a.1 zero_lt_one)] with p hp
  refine .of_forall fun X=>?_
  apply le_trans _ (b X p.2)
  rw [priced,weighted,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (m.nn _)]
  exact mul_le_mul_of_nonneg_left (d p.1 hp X) (norm_nonneg _)

theorem joint_radial (n:ℕ) (t:DepthPoint):
    Continuous (fun p:E×ℝ=>iteratedDeriv n (B.radial v w G (J p.1) t) p.2):=by
  have e (p:E×ℝ):iteratedDeriv n (B.radial v w G (J p.1) t) p.2=
      G.rho t • iteratedDeriv n (B.avg v w (J p.1) t) p.2:=
    iteratedDeriv_const_smul ((contDiff_infty.mp
      (B.avg_orders v w (h.insert p.1) t).1 n).contDiffAt) (G.rho t)
  simp_rw [e]
  exact (B.joint_avg v w h n t).const_smul _

theorem joint_order {n:ℕ} (b:B.LocalBound v w G n):
    Continuous (fun p:E×ℝ=>B.native v w G (J p.1) n p.2):=by
  simp_rw [fun p e=>(B.actual v w G (h.insert p) b e).2.2.symm]
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨U,m,d⟩:=h.cap a.1
  obtain ⟨z,q,k⟩:=b (|a.2| +1) (by positivity)
  obtain ⟨C,_,f⟩:=k (∫ X,U X^2 ∂μ)
  apply continuousAt_of_dominated
    (F:=fun (p:E×ℝ) t=>iteratedDeriv n (B.radial v w G (J p.1) t) p.2)
    (bound:=fun t=>C*t.val^z)
    (.of_forall fun p=>(B.radial_meas v w G (h.insert p.1) n p.2).aestronglyMeasurable) _
    ((radial_integrable q).const_mul C)
  · exact .of_forall fun t=>(B.joint_radial v w G h n t).continuousAt
  filter_upwards [continuousAt_fst (p:=a) (Metric.ball_mem_nhds a.1 zero_lt_one),
    continuousAt_snd (p:=a) (Metric.ball_mem_nhds a.2 zero_lt_one)] with p hp he
  have l:amount (J p.1)≤∫ X,U X^2 ∂μ:=integral_mono (h.insert p.1).square (m.all 2)
    (fun X=>pow_le_pow_left₀ (norm_nonneg _) (d p.1 hp X) _)
  exact .of_forall fun t=>(B.radial_norm v w G (h.insert p.1) n t p.2).trans
    (f (h.insert p.1) l t p.2 (inside t he))

end Chords
end UV.CriticalWilson
