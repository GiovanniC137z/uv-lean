import UV.ZeroBoxExpression
import UV.ZeroBoxSigned

/-! Absorb the constant Fourier factor into each charged vertex. The discrete image integral is exactly the normalized sum over lifted periodic modes, with continuous geometric-time integration. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {S L : Type*} [MeasurableSpace S] [DecidableEq L] [Fintype L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H : RootedHopping ι} {m : ℝ} (hm : 0<m)
local notation "Args" => S × (L → V)
variable (μ : Measure S) {r : S → ℝ}
  (hI : ∀ s,|r s|≤1) {F : CTField (S × (L → OSFourSpace)) ℂ}

omit [Fintype L] in
include hm hI in
theorem normalized_image (h : Expression H m r F) {R : ℝ} (hR : 1≤R) (q : L → V) :
    ((2*Real.pi)⁻¹ ^ 3 : ℝ) • imageSum μ F (reciprocal R) q =
      ∫ s, ((2*Real.pi*R)⁻¹ ^ 3 : ℝ) •
        (∑' k : Mode,∫ t : ℝ,F (s,q) (t,node (reciprocal R) k)) ∂μ := by
  obtain ⟨_,_,ha⟩ := winding H hm (Q:=Args) (r:=r ∘ Prod.fst) (F:=F)
    (fun s => hI s.1) (expression_jet hm h 0).base 0
  obtain ⟨hp,hs⟩ := reciprocal_positive hR
  rw [imageSum,←integral_smul]
  apply integral_congr_ae
  filter_upwards with s
  rw [(ha _ hp hs (s,q)).1,smul_smul,reciprocal_volume]

omit [Fintype L] in
include hm hI in
theorem normalized_integral (h : Expression H m r F) (q : L → V) :
    ((2*Real.pi)⁻¹ ^ 3 : ℝ) • total μ F q =
      ∫ s, ((2*Real.pi)⁻¹ ^ 3 : ℝ) •
        (∫ k,∫ t : ℝ,F (s,q) (t,k)) ∂μ := by
  obtain ⟨_,ha⟩ := raw_control H hm (Q:=Args) (r:=r ∘ Prod.fst) (F:=F)
    (fun s => hI s.1) (expression_jet hm h 0).base
  rw [total,←integral_smul]
  apply integral_congr_ae
  filter_upwards with s
  exact congrArg (fun v : ℂ => ((2*Real.pi)⁻¹ ^ 3 : ℝ) • v)
    (integral_prod_symm _ (ha (s,q)).joint)

end UV.BoxLimit