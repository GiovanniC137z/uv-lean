import UV.ChordFinishSmooth
import UV.ChordAverage
import UV.ChordLog

/-! In the dimensionless chart the charged length unit is √κ. The photon
distance remains the original common physical radius on the flat torus. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open UV.SectorPlane.WilsonKernel
open scoped ComplexConjugate Matrix.Norms.L2Operator ContDiff Topology
local notation "V" => OSFourSpace
variable {m : ℝ}

open ChordUnits
attribute [local instance] Measure.Subtype.measureSpace
variable {L κ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]


def loss (L : ℝ) := (1+‖L‖)^7

theorem loss_one (L : ℝ) : 1 ≤ loss L := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))

theorem jet_scale {A : V → V} (ha : ContDiff ℝ ∞ A) {R : ℝ} (hr : 1≤R)
    (hb : ∀ k : ℕ, k ≤ 6 → ∀ z, ‖iteratedFDeriv ℝ k A z‖ ≤ R)
    (L : ℝ) (k : ℕ) (hk : k ≤ 6) (z : V) :
    ‖iteratedFDeriv ℝ k (rescale L A) z‖ ≤ loss L * R := by
  let g := L • ContinuousLinearMap.id ℝ V
  have hg : ‖g‖≤1+‖L‖ := by
    rw [show g=L • ContinuousLinearMap.id ℝ V from rfl,norm_smul,ContinuousLinearMap.norm_id,mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have h := contDiff_infty.mp (ha.comp g.contDiff) k
  change ‖iteratedFDeriv ℝ k (fun x => L • (A ∘ g) x) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' h.contDiffAt,norm_smul,
    g.iteratedFDeriv_comp_right (contDiff_infty.mp ha k) z le_rfl]
  apply (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (norm_nonneg _)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply (mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (mul_le_mul (hb k hk _) ((pow_le_pow_left₀ (norm_nonneg _) hg k).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hk))
      (by positivity) (zero_le_one.trans hr)) (by positivity) (by positivity)).trans_eq
  unfold loss; ring

omit [IsProbabilityMeasure P] in
theorem scaled_moment {R : DepthPoint × Ω → ℝ}
    (mom : ∀ p : ℕ, ∃ C : ℝ, ∃ k : ℕ, ∀ r : DepthPoint, Integrable (fun X => R (r,X) ^ p) P ∧
      (∫ X, R (r,X) ^ p ∂P) ≤ C * (r.val⁻¹)^k) (L : ℝ) :
     ∀ p : ℕ, ∃ C : ℝ, ∃ k : ℕ, ∀ r : DepthPoint, Integrable (fun X => (loss L*R (r,X)) ^ p) P ∧
      (∫ X, (loss L*R (r,X)) ^ p ∂P) ≤ C * (r.val⁻¹)^k := by
  intro p
  obtain ⟨C,k,h⟩ := mom p
  refine ⟨loss L^p*C,k,fun r => ?_⟩
  simp_rw [mul_pow]
  refine ⟨(h r).1.const_mul _,?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h r).2 (pow_nonneg (zero_le_one.trans (loss_one L)) _)

theorem zero_field_weight (hd : ChordFrame) (hm : 0<m) (b : Background)
    (hp : LatticePeriodic (hd.basis) b.A) : chordDet hd b.hs 0 m b.ha.continuous = 1 := by
  have h := chordDet_limit hd hm b.hs b.ha hp 0
  have z (k l : TorusMode) : relativeFourierBlock hd b.hs 0 b.ha.continuous k l=0 := by
    ext i j
    rw [relative_chord_fourier_entry]
    simp [relativeChordEndpoint]
  have g (s : Finset TorusMode) :
      spinCut (relativeSpinMatrix hd b.hs 0 m b.ha.continuous) s = 0 := by
    ext i j; simp [spinCut,relativeSpinMatrix,z]
  apply tendsto_nhds_unique h
  simp only [g,add_zero,Matrix.det_one]; exact tendsto_const_nhds

def vacuum (hd : ChordFrame) (κ m : ℝ) (A : DepthPoint × Ω → V → V)
    (e : ℝ) (y : DepthPoint × Ω) : ℂ :=
  limUnder atTop (fun s : Finset TorusMode =>
    (1+spinCut (physicalSpin hd (sqrt (κ*y.1.val)) e m (A y)) s).det)

def SmoothVacuum (P : Measure Ω) (ρ : DepthPoint → ℝ)
    (U : ℝ → DepthPoint × Ω → ℂ) : Prop :=
  let W := fun (e : ℝ) (y : DepthPoint × Ω) => ρ y.1 • U e y
  let μ := volume.prod P
  (∀ e y, 0 < (U e y).re ∧ (U e y).im = 0) ∧
    (∀ y, U 0 y = 1) ∧ ContDiff ℝ ∞ (fun e => ∫ y,W e y ∂μ) ∧
      ∀ (n : ℕ) (e : ℝ), Integrable (fun y => iteratedDeriv n (fun v => W v y) e) μ ∧
      iteratedDeriv n (fun v => ∫ y,W v y ∂μ) e=∫ y,iteratedDeriv n (fun v => W v y) e ∂μ

theorem full_vacuum (hd : ChordFrame) (hm : 0<m) (hκ : 0<κ)
    (A : DepthPoint × Ω → V → V) (ha : ∀ y, ContDiff ℝ ∞ (A y))
    (ma : Measurable (Function.uncurry A)) (hp : ∀ y, LatticePeriodic (hd.basis) (A y))
    (R : DepthPoint × Ω → ℝ) (mr : Measurable R) (hr : ∀ y, 1≤R y)
    (hb : ∀ y (k : ℕ), k ≤ 6 → ∀ z, ‖iteratedFDeriv ℝ k (A y) z‖ ≤ R y)
    (mom : ∀ p : ℕ, ∃ C : ℝ, ∃ k : ℕ, ∀ r : DepthPoint, Integrable (fun X => R (r,X) ^ p) P ∧
      (∫ X, R (r,X) ^ p ∂P) ≤ C * (r.val⁻¹)^k)
    {ρ : DepthPoint → ℝ} (mρ : Measurable ρ) {a K : ℝ} (hh : 0<a)
    (cap : ∀ r : DepthPoint, ‖ρ r‖ ≤ K*(r.val^4*exp (-a*(r.val⁻¹)^3))) :
    SmoothVacuum P ρ (vacuum hd κ m A) := by
  let L := sqrt κ
  have hl : 0<L := sqrt_pos.mpr hκ
  let b := fun y : DepthPoint × Ω => Background.mk
    (rescale L (A y)) (by have := ha y; unfold rescale; fun_prop)
    (sqrt y.1.val) ⟨sqrt_pos.mpr y.1.property.1,sqrt_le_one.mpr y.1.property.2⟩
    (loss L*R y) (one_le_mul_of_one_le_of_one_le (loss_one L) (hr y))
    (jet_scale (ha y) (hr y) (hb y) L)
  have pb (y) : LatticePeriodic ((hd.dilate hl).basis) (b y).A := periodic hd hl (hp y)
  have mb : Measurable (fun p : (DepthPoint × Ω) × V => (b p.1).A p.2) :=
    measurable_const.smul (ma.comp (measurable_fst.prodMk (measurable_const.smul measurable_snd)))
  have eq : vacuum hd κ m A = fun e y =>
      chordDet (hd.dilate hl) (b y).hs e (L*m) (b y).ha.continuous := by
    funext e y
    unfold vacuum chordDet
    rw [sqrt_mul hκ.le]
    exact congrArg (fun X => limUnder atTop (fun s : Finset TorusMode => (1+spinCut X s).det))
      (relative_chord_scaled_matrix hd hl (b y).hs e m (ha y).continuous)
  rw [eq]
  refine ⟨fun e y => positive _ (mul_pos hl hm) (b y) (pb y) e,
    fun y => zero_field_weight _ (mul_pos hl hm) (b y) (pb y),?_⟩
  exact average _ (mul_pos hl hm) b mb pb (fun y => sq_sqrt y.1.property.1.le)
    (measurable_const.mul mr) (scaled_moment mom L) mρ hh cap (background_response _ (mul_pos hl hm))

end UV.RelativeSoft.Chord
