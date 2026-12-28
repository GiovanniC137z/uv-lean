import UV.OpticalEndpointCircleIncrement
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Dyadic interpolation and an almost sure uniform limit on the entire unit interval. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real UV.OpticalPairVolume

set_option maxHeartbeats 1600000

open ProbabilityTheory
namespace CircleClock

open private UV.OpticalPairVolume.eventually_small_union from UV.NeutralTipDyadicBounds
abbrev Curve := C(unitInterval,ℝ)
scoped instance : MeasurableSpace Curve := borel _
scoped instance : BorelSpace Curve := ⟨rfl⟩

def mesh (n i : ℕ) : ℝ := i/(2:ℝ)^n
def grid (z : Noise) (n : ℕ) : NeutralGrid := fun i => z (bar (mesh n i))
def polygon (z : Noise) (n : ℕ) := neutralGridPolygon n (grid z n)

theorem nested (z : Noise) (n : ℕ) : neutralGridEven (grid z (n+1))=grid z n := by
  funext i
  change z (bar (mesh (n+1) (2*i)))=z (bar (mesh n i))
  unfold mesh
  push_cast
  rw [pow_succ]
  field_simp

theorem uniform_edges :
    ∀ᵐ z ∂noise, ∀ᶠ n in atTop, ∀ i : ℕ,i<2^n→
      |grid z n i-grid z n (i+1)| < neutralMeshRatio^n := by
  let q := neutralMeshRatio
  have hq : 0<q := by norm_num [q,neutralMeshRatio]
  let edges (n : ℕ) := ⋃ i : Fin (2^n), {z : Noise | q^n≤|grid z n i-grid z n (i.val+1)|}
  have he (n : ℕ) : noise.real (edges n) ≤ fourthConstant*(1/(2*q^4))^n := by
    have edge (i : Fin (2^n)) : noise.real {z : Noise | q^n≤|grid z n i-grid z n (i.val+1)|}
        ≤ fourthConstant*(1/2^n)^2/(q^n)^4 := by
      have d : mesh n i - mesh n (i.val+1) = -(1/(2:ℝ)^n) := by
        unfold mesh
        push_cast
        ring
      exact (tail (by dsimp [mesh]; positivity : 0≤mesh n i)
        (by dsimp [mesh]; positivity : 0≤mesh n (i.val+1)) (pow_pos hq n)).trans_eq
          (by rw [d,neg_sq])
    refine (measureReal_iUnion_fintype_le (μ:=noise) _).trans ((Finset.sum_le_sum fun i _ =>
      edge i).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [div_pow,div_pow,one_pow,mul_pow,show (q^4)^n=(q^n)^4 by rw [←pow_mul,←pow_mul,Nat.mul_comm 4]]
    field_simp
    ring
  have a := UV.OpticalPairVolume.eventually_small_union noise edges fourth_nonneg (q:=1/(2*q^4))
    (by positivity) (by norm_num [q,neutralMeshRatio]) he
  filter_upwards [a] with z hz
  filter_upwards [hz] with n hn
  exact fun i hi=>lt_of_not_ge fun hh=>hn (mem_iUnion.mpr ⟨⟨i,hi⟩,hh⟩)

def raw (z : Noise) : Curve := limUnder atTop (polygon z)

theorem uniform : ∀ᵐ z ∂noise,Tendsto (polygon z) atTop (𝓝 (raw z)) := by
  let q := neutralMeshRatio
  filter_upwards [uniform_edges] with z good
  obtain ⟨N,hN⟩ := eventually_atTop.mp good
  have hq : 0<q := by norm_num [q,neutralMeshRatio]
  have lt : q<1 := by norm_num [q,neutralMeshRatio]
  have gap (j : ℕ) : dist (polygon z (j+N)) (polygon z ((j+1)+N)) ≤ q^(N+1)*q^j := by
    let k := j+N
    have g := hN (k+1) (by dsimp [k]; omega)
    have e := neutral_polygon_refine k (grid z (k+1)) (pow_nonneg hq.le (k+1)) (fun i hi => (g i hi).le)
    rw [nested] at e
    rw [show j+1+N=k+1 by dsimp [k]; omega,←pow_add,show N+1+j=k+1 by dsimp [k]; omega]
    exact e
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (q^(N+1)) lt gap)
  have lim : Tendsto (polygon z) atTop (𝓝 v) := (tendsto_add_atTop_iff_nat N).mp hv
  rwa [raw,lim.limUnder_eq]

theorem observed : AEMeasurable raw noise := by
  apply aemeasurable_of_tendsto_metrizable_ae' (f:=fun n z=>polygon z n) _ uniform
  exact fun n => ((neutral_polygon_continuous n).measurable.comp
    (measurable_pi_lambda _ fun _=>measurable_pi_apply _)).aemeasurable

def path := observed.mk raw

theorem path_measurable : Measurable path := observed.measurable_mk

theorem path_limit : ∀ᵐ z ∂noise,Tendsto (polygon z) atTop (𝓝 (path z)) := by
  filter_upwards [observed.ae_eq_mk,uniform] with z hz h
  rwa [path,←hz]

end CircleClock

end UV.OpticalMoment
