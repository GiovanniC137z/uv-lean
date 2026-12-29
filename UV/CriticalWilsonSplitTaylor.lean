import UV.CriticalWilsonTip

/-! Pointwise split and integration with the exact radial power retained on the discarded interval. This treats ordinary derivatives and Taylor coefficients with one estimate. -/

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
open scoped Asymptotics
open private UV.HeatLinkDeterminant.segment UV.HeatLinkDeterminant.cutoff from UV.ChordChargeWindow
local notation "ν" => (volume:Measure DepthPoint)
variable {ρ z C e:ℝ}

theorem remainder (N:ℕ) (t:DepthPoint) {f:ℝ→ℂ} (s:ContDiff ℝ ∞ f)
    (p:0<ρ) (c:0≤C) (h:|e|≤1) (v:‖f e‖≤ C*t.val^z)
    (u:∀ k≤N+1,∀ x:ℝ,|x|≤t.val^ρ→‖iteratedDeriv k f x‖≤C*t.val^z):
    ‖f e-∑ k∈Finset.range (N+1),chargeTerm f e k‖≤debt N z ρ C e t:=by
  have a:=t.property.1
  unfold debt tip
  by_cases b:t.val ∈ Ioc 0 (|e|^(1/ρ))
  · rw [indicator_of_mem b]
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    apply (norm_sub_le ..).trans
    have term (k:ℕ) (l:k∈Finset.range (N+1)):‖chargeTerm f e k‖≤C*t.val^z:=by
      have d:(k.factorial:ℝ)⁻¹≤1:=inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)
      simp only [chargeTerm,norm_smul,norm_mul,Real.norm_eq_abs,abs_inv,abs_pow,
        abs_of_nonneg (Nat.cast_nonneg k.factorial : (0:ℝ) ≤ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ d (by positivity)
        (pow_le_one₀ (abs_nonneg _) h))).trans
        (u k (Finset.mem_range.mp l).le 0 (by rw [abs_zero];positivity))
    apply (add_le_add v ((norm_sum_le ..).trans (Finset.sum_le_sum term))).trans_eq
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    push_cast
    ring
  rw [indicator_of_notMem b,mul_zero,add_zero]
  have d:=UV.HeatLinkDeterminant.cutoff (e:=e) p (le_of_not_ge fun v=>b ⟨a,v⟩)
  exact UV.HeatLinkDeterminant.segment s N fun x hx=>u _ le_rfl x (hx.trans d)

def poly (A:ℕ→ℂ) (N:ℕ) (e:ℝ):= ∑ k∈Finset.range (N+1),e^k • A k

def ExpansionAt (F:ℝ→ℂ) (A:ℕ→ℂ) (N:ℕ):Prop:=
  (fun e=>F e-poly A N e) =o[𝓝 0] (fun e:ℝ=>|e|^N)

def Quantified (F:ℝ→ℂ) (A:ℕ→ℂ) (N:ℕ) (p:ℝ):Prop:=
  ∃ B:ℝ,0≤B ∧ ∀ e,|e|≤1 → ‖F e-poly A N e‖≤B*|e|^(N+1)+(N+2:ℝ)*B*|e|^p

theorem Quantified.expansion {F:ℝ→ℂ} {A:ℕ→ℂ} {N:ℕ} {p:ℝ}
    (a:Quantified F A N p) (l:(N:ℝ)<p):ExpansionAt F A N:=by
  obtain ⟨_,_,b⟩:=a
  exact charge_remainder_small N l (fun e=>F e-poly A N e) b


end UV.CriticalWilson
