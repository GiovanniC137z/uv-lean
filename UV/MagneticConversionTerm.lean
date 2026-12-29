import UV.MagneticConversionIntegrand

/-! Fubini for the width expansion on a core vector. Compact momentum support is used only to put this core in the domain. -/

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
variable {α:Type} [MeasurableSpace α] {ν:Measure α} [SFinite ν]
local notation "π₀" => mom.prod ν
namespace Channel
variable (D:Channel ν) (B:Chart μ η) (u:Ratio Λ)


theorem term_sum {f:S×α→X} (h:D.packet f):HasSum (fun n=>D.term B u n f) (D.readout B u f):=by
  obtain ⟨m,r,p,q⟩:=h
  let H (n:ℕ) (x:S×α):=B.act (u.piece n) (D.product n f x)
  have w (n:ℕ):= ((D.local_bound n p q).data m)
  have z (n:ℕ):Integrable (H n) π₀:=
    (B.act (u.piece n)).integrable_comp (w n).1
  have k:Summable (fun n=>∫ x,‖H n x‖ ∂π₀):=by
    refine Summable.of_nonneg_of_le (fun _=>integral_nonneg fun _=>norm_nonneg _) ?_
      (((((budget_sum r).mul_left ((1+r)^5)).mul_left D.C).mul_right
        (size mom tail*size ν D.b)).mul_right (size π₀ f))
    intro n
    exact (integral_mono (z n).norm (w n).1.norm (fun _=>B.contract _ _)).trans (w n).2
  have b:=hasSum_integral_of_summable_integral_norm z k
  have e (n:ℕ):(∫ x,H n x ∂π₀)=D.term B u n f:=
    (B.act (u.piece n)).integral_comp_comm (w n).1
  have a (x:S×α):(∑' n,H n x)=D.raw B u f x:=(D.raw_sum B u f x).tsum_eq
  simp_rw [a,e] at b
  exact b

theorem readout_add {f g:S×α→X} (h:D.packet f) (k:D.packet g):
    D.readout B u (fun x=>f x+g x)=D.readout B u f+D.readout B u g:=by
  rw [readout,readout,readout,←integral_add (D.raw_mem B u h) (D.raw_mem B u k)]
  simp [raw,smul_add]

omit [SFinite ν] in
theorem readout_smul (r:ℂ) (f:S×α→X):
    D.readout B u (fun x=>r • f x)=r • D.readout B u f:=by
  rw [readout,readout,←integral_smul]
  simp only [raw,map_smul,smul_comm r]


end Channel
end UV.Conversion
