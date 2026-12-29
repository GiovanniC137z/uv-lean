import UV.CriticalWilsonAverage

/-! Charge bounds after Maxwell averaging hold absolutely, before any cancellation between samples. The constants are uniform on bounded sets of L² insertions. -/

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
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
local notation "μ" => commonGaussian 4
variable {J:Sample→ℂ} (h:Insert J)

def Paid (n:ℕ) (z:ℝ) (E:DepthPoint→Set ℝ):Prop:=
  ∀ M:ℝ, ∃ C:ℝ,0≤C ∧ ∀ {J:Sample→ℂ},Insert J → amount J≤M → ∀ t e,e∈E t →
    (∫ X,‖B.priced v w J n t e X‖ ∂μ) ≤ C*B.bill t*t.val^z

theorem settle {n:ℕ} {z ε:ℝ} {E:DepthPoint→Set ℝ}
    (hε:0<ε) (a:B.Price v w n ε z E):B.Paid v w n z E:=by
  obtain ⟨C,c,k,b⟩:=a
  obtain ⟨T,p⟩:=B.readouts hε
  intro M
  refine ⟨C*(|T (k*2)| + |M|),by positivity,?_⟩
  intro J h hj t e he
  obtain ⟨U,d,q⟩:=p t
  have l:=B.bill_pos t
  have r:=t.property.1
  have s:0≤C*B.bill t*t.val^z:=by positivity
  obtain ⟨i,f⟩:=d.weight h k
  have u (X:Sample):‖B.priced v w J n t e X‖≤C*B.bill t*t.val^z*(U X^k*‖J X‖):=by
    rw [priced,norm_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (b t X _ (q X).some e he) (norm_nonneg _)
  apply (integral_mono (B.priced_int v w h n t e).norm (i.const_mul _) u).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (f.trans (add_le_add le_rfl (hj.trans (le_abs_self _)))) s).trans_eq
  ring

theorem low_paid (n:ℕ) (hn:n≤2) {ε:ℝ} (hε:0<ε):
    B.Paid v w n (costPower B.α ε n) (fun _=>univ):=
  B.settle v w hε (B.low_price v w ε n hn)

theorem global_paid (n:ℕ):
    B.Paid v w n (costPower B.α 1 (Point.reach n)) (fun _=>univ):=
  B.settle v w zero_lt_one (B.global_price v w 1 n)

theorem window_paid (n:ℕ) (z:ℝ) {K ρ:ℝ} (k:0≤K) (a:0≤ρ) (p:0<7*B.α-6+4*ρ):
    B.Paid v w n z (window K ρ):=by
  obtain ⟨ε,d,g⟩:=B.feasible a p
  exact B.settle v w d (B.window_price v w k g n z)

end Chords
end UV.CriticalWilson
