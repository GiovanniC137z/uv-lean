import UV.CriticalWilsonMixedNormPeriod

/-! The same squared kernel controls every charge. Minkowski is applied at exponent h/2 to the scalar envelope before the spin multiplicity is restored. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
variable (D : ChordFrame) {r σ : ℝ} (hr : 0<r) (r1 : r≤1) (hs : 0<σ) (s : ℝ)
variable {p : ℝ} (hp : 1 ≤ p)
variable {f : Sample → V → V → ℝ≥0∞} {P : ℝ}

def solid (D : ChordFrame) (f : Sample → V → V → ℝ≥0∞) (X : Sample) :=
  ∫⁻ x, ∫⁻ y, (spread D f X x y)^2 ∂cellVolume D.basis ∂cellVolume D.basis

theorem solid_bound (D : ChordFrame) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ}, 0<σ → σ≤1 → ∀ {p P : ℝ}, 1≤p → 0≤P →
    ∀ {f}, LiftCap (2*p) σ (ENNReal.ofReal P) f →
      Cap μ₄ p (solid D f) (ENNReal.ofReal ((C*P/σ^3)^2)) := by
  obtain ⟨C,c,v⟩ := coat_square D.basis
  have vo := box_volume_pos D
  refine ⟨√(C*boxVolume D),sqrt_nonneg _,?_⟩
  intro σ hs h1 p P hp n f a
  have ep := zero_lt_one.trans_le hp
  have q (x : V) : Cap μ₄ p
      (fun X => ∫⁻ y, (spread D f X x y)^2 ∂cellVolume D.basis)
      ((ENNReal.ofReal P)^2 * ENNReal.ofReal (C/σ^6)) := by
    have j : Measurable (fun u : Sample × V => (spread D f u.1 x u.2)^2) :=
      ((a.periodic D).comp (measurable_fst.prodMk (measurable_const.prodMk
        measurable_snd))).pow_const 2
    have w := integrate (K:=fun X y => (spread D f X x y)^2) (ν:=cellVolume D.basis)
      (B:=fun y => (ENNReal.ofReal P*coat D.basis σ (y-x))^2) hp j
      (fun y => (a.cell D (by linarith) x y).two)
    apply w.upper _ ep.le
    simp_rw [mul_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    exact mul_le_mul_left' (v hs h1 x) _
  have g : Measurable (fun u : Sample × V =>
      ∫⁻ y, (spread D f u.1 u.2 y)^2 ∂cellVolume D.basis) :=
    Measurable.lintegral_prod_right'
      (((a.periodic D).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).pow_const 2)
  have b := integrate (ν:=cellVolume D.basis)
    (K:=fun X x => ∫⁻ y, (spread D f X x y)^2 ∂cellVolume D.basis)
    (B:=fun _ => (ENNReal.ofReal P)^2*ENNReal.ofReal (C/σ^6)) hp g q
  have e : cellVolume D.basis univ=ENNReal.ofReal (boxVolume D) := by
    rw [cellVolume,Measure.restrict_apply_univ,boxVolume,measureReal_def,
      ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]
  apply b.upper _ ep.le
  rw [lintegral_const,e,←ENNReal.ofReal_pow n,
    ←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (by positivity),
    div_pow,mul_pow,sq_sqrt (by positivity)]
  exact le_of_eq (by congr 1;ring)


end UV.CriticalWilson.MixedNorm
