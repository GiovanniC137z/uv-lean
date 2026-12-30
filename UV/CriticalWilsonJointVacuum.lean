import UV.CriticalWilsonJointIntegrated

/-! The common vacuum section is fixed before forming the quotient. Its constant term is the average of the actual free product and is bounded away from zero, including at the empty set. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Chords

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
open UV.HeatLinkMarks.ElectricOrders
variable (B : Chords) {l : ℕ} (v w : Fin l → SpinSpace B.D.basis)
variable (t : DepthPoint) {J : Sample → ℂ}
variable (G : Ground)
local notation "Z" => (DepthPoint × Sample)
local notation "ν" => (volume : Measure DepthPoint)

def finiteFree (i : Boxes) :=
  B.compressed (l:=0) Fin.elim0 Fin.elim0 G (fixed_one B.D 1) i

theorem vacuum_sample (i : Boxes) (z : Z) :
    B.sampleBox (l:=0) Fin.elim0 Fin.elim0 G (fun _ => 1) 0 i z =
      (↑(G.rho z.1 * (∏ k ∈ i.1, B.freeFactor z.1 k)):ℂ) := by
  rw [sampleBox,B.free_box,B.free_product,mul_one,Complex.real_smul,Complex.ofReal_mul]

theorem finiteFree_positive (gap : 2*B.α < G.d-1) (i : Boxes) :
    1 ≤ (B.finiteFree G i 0).re ∧ (B.finiteFree G i 0).im = 0 := by
  let R := fun z : Z => G.rho z.1 * (∏ k ∈ i.1, B.freeFactor z.1 k)
  have hi : Integrable R totalLaw := by
    have k := B.sampleBox_int (l:=0) Fin.elim0 Fin.elim0 G gap (constant_insert 1) 0 i
    rw [funext (B.vacuum_sample G i)] at k
    simpa only [Complex.ofReal_re] using k.re
  have le (z : Z) : G.rho z.1 ≤ R z := by
    apply le_mul_of_one_le_right (rho_nn G z.1)
    simpa using Finset.prod_le_prod (s:=i.1) (fun _ _ => zero_le_one)
      (fun k _ => B.freeFactor_one z.1 k)
  have low := integral_mono (G.integrable.comp_fst μ) hi le
  rw [integral_fun_fst,G.mass] at low
  rw [finiteFree,B.compressed_eq _ _ _ _ gap,funext (B.vacuum_sample G i)]
  simp only [integral_complex_ofReal,Complex.ofReal_re,Complex.ofReal_im,and_true]
  simpa using low

theorem simultaneous_free (gap : 2*B.α < G.d-1) (n : ℕ) :
    Tendsto (fun i => B.finiteFree G i n) atTop (𝓝 (B.vjet G n)) :=
  B.compressed_limit (l:=0) Fin.elim0 Fin.elim0 G (fixed_one B.D 1) gap n

theorem vjet_ge_one (gap : 2*B.α < G.d-1) : 1 ≤ (B.vjet G 0).re :=
  ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (B.simultaneous_free G gap 0))
    (.of_forall fun i => (B.finiteFree_positive G gap i).1)

theorem vjet_ne_zero (gap : 2*B.α < G.d-1) : B.vjet G 0 ≠ 0 := by
  intro he
  have hn := B.vjet_ge_one G gap
  rw [he,Complex.zero_re] at hn
  exact (not_le_of_gt zero_lt_one) hn

end UV.CriticalWilson.Chords
