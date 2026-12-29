import UV.CriticalWilsonDensity

/-! After radial weighting the absolute Maxwell averages can be estimated by an integrable power, including the borderline case. -/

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
variable (G:Ground)
local notation "μ" => commonGaussian 4
local notation "ν" => (volume:Measure DepthPoint)
variable {J:Sample→ℂ} (h:Insert J)

def Major (n:ℕ) (z:ℝ) (E:DepthPoint→Set ℝ):Prop:=
  ∀ M:ℝ, ∃ C:ℝ,0≤C ∧ ∀ {J:Sample→ℂ},Insert J → amount J≤M → ∀ t e,e∈E t →
    B.magnitude v w G J n t e≤C*t.val^z

theorem combine {n:ℕ} {p q z:ℝ} {E:DepthPoint→Set ℝ}
    (c:B.Absorbs G p) (b:B.Paid v w n q E) (l:z≤p+q):
    B.Major v w G n z E:=by
  obtain ⟨A,a,u⟩:=c
  intro M
  obtain ⟨C,d,f⟩:=b M
  refine ⟨A*C,by positivity,?_⟩
  intro J h j t e he
  have r:=t.property.1
  rw [magnitude_eq]
  apply (mul_le_mul_of_nonneg_left (f h j t e he) (rho_nn G t)).trans
  calc
    _ = (G.rho t*B.bill t)*(C*t.val^q):=by ring
    _ ≤ (A*t.val^p)*(C*t.val^q):=mul_le_mul_of_nonneg_right (u t) (by positivity)
    _ ≤ _:=by
      rw [mul_mul_mul_comm A,←rpow_add r]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge r t.property.2 l) (by positivity)

theorem zeroth (a:B.Admitted G):
    B.Major v w G 0 G.d (fun _=>univ):=
  B.combine v w G (B.at_threshold G a) (B.low_paid v w 0 (by decide) zero_lt_one) (by simp [costPower])

theorem critical_two (a:B.Admitted G) {z:ℝ} (p:z<B.α-1) (n:ℕ) (l:n≤2):
    B.Major v w G n z (fun _=>univ):=by
  let ε:=(B.α-1-z)/2
  have he:0<ε:=by unfold ε;linarith
  have hd:3*B.α≤G.d-1:=by
    rcases a with a|⟨a,_⟩
    · exact a.le
    exact a.ge
  apply B.combine v w G (B.at_threshold G a) (B.low_paid v w n l he)
  have h:B.α>0:=B.hα
  have k: (n:ℝ)≤2:=by exact_mod_cast l
  have b:=mul_le_mul_of_nonneg_left k (by positivity:0≤1+B.α+ε)
  unfold costPower toll
  unfold ε at b ⊢
  linarith

theorem strict_orders (a:B.Strict G) (n:ℕ) (z:ℝ):
    B.Major v w G n z (fun _=>univ):=
  B.combine v w G (B.strict G a (z-costPower B.α 1 (Point.reach n))) (B.global_paid v w n) (by linarith)

theorem window_orders (a:B.Admitted G) {K ρ:ℝ} (k:0≤K) (u:0≤ρ) (p:0<7*B.α-6+4*ρ)
    (n:ℕ) (z:ℝ):
    B.Major v w G n z (window K ρ):=
  B.combine v w G (B.at_threshold G a) (B.window_paid v w n (z-G.d) k u p) (by linarith)

end Chords
end UV.CriticalWilson
