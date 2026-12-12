import UV.OrderedMaxwellConvergence
import UV.WilsonProperSource

/-! Expand the Maxwell characteristic function in ordered photon pairs.
Each pair chooses two owners and one channel, independently. This gives the
same contractions as the labelled Wick recurrence with the 2^p p! factor
already accounted for. -/

noncomputable section
open MeasureTheory Finset UV.SectorPlane
open scoped Classical
namespace UV.OrderedMaxwell
open OrderedTwoBandPath

variable {n p : ℕ}

abbrev Edge (n : ℕ) := OrderedGraphVertices n × OrderedGraphVertices n × Bool
abbrev Word (p n : ℕ) := Fin p → Edge n
def channel (b : Bool) := if b then OrderedPhotonKind.coulomb else OrderedPhotonKind.transverse
def src (L : Word p n) (i : Fin p) := (L i).1
def dst (L : Word p n) (i : Fin p) := (L i).2.1
def channels (L : Word p n) (i : Fin p) := channel (L i).2.2

def frequencyWeight (a : ℝ) (P : OrderedGraphVertices n → OrderedTwoBandPath)
    (L : Word p n) (q : Fin p → OSFourSpace) : ℂ :=
  ∏ i, ((((2*Real.pi)^(-4:ℤ):ℝ):ℂ)) *
    (channels L i).sewn a (P (src L i)) (P (dst L i)) (orderedPhotonChart (q i))

theorem variance_expansion (p : ℕ) {a : ℝ} (ha : 0<a)
    (P : OrderedGraphVertices n → OrderedTwoBandPath) :
    (maxwellVariance P (fun _ => 1) a : ℂ)^p =
      ∑ L : Word p n, ∫ q, frequencyWeight a P L q := by
  let K := fun u : Edge n => (photonCovariance (channel u.2.2) a (P u.1) (P u.2.1) : ℂ)
  have hv : (maxwellVariance P (fun _ => 1) a:ℂ) = ∑ u, K u := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,K,maxwellVariance,one_mul,
      Complex.ofReal_sum,Complex.ofReal_add,channel,if_true,Bool.false_eq_true,if_false,photonCovariance]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => add_comm _ _
  rw [hv,Fintype.sum_pow]
  apply sum_congr rfl
  intro L _
  rw [show (∫ q, frequencyWeight a P L q) = _ from
    integral_fintype_prod_volume_eq_prod (fun i q => ((((2*Real.pi)^(-4:ℤ):ℝ):ℂ)) *
      (channels L i).sewn a (P (src L i)) (P (dst L i)) (orderedPhotonChart q))]
  apply prod_congr rfl
  intro i _
  rw [integral_const_mul,ordered_photon_chart_preserving.integral_comp
    orderedPhotonChart.measurableEmbedding ((channels L i).sewn a (P (src L i)) (P (dst L i)))]
  exact photon_frequency_covariance _ _ _ ha

theorem gaussian_pairs {a : ℝ} (ha : 0<a) (P : OrderedGraphVertices n → OrderedTwoBandPath)
    (μ : Measure (OrderedTwoBandPath → ℝ))
    (hμ : IsProjectiveLimit (α := fun _ => ℝ) μ (maxwellKernel ha).family) (q : ℝ) :
    HasSum (fun p : ℕ => (-1:ℂ)^p * (q:ℂ)^(2*p) *
      (∑ L : Word p n, ∫ k, frequencyWeight a P L k) / (2^p*(p.factorial:ℂ)))
      (∫ X, Complex.exp (-Complex.I*(q:ℂ)*(∑ i, (X (P i):ℂ))) ∂μ) := by
  simpa only [Complex.ofReal_one,one_mul,variance_expansion _ ha P] using
    charged_gaussian_series ha μ hμ P (fun _ => 1) q

open private mixed_exponential from UV.WilsonRelativeVertices

def externalSource (P : OrderedGraphVertices n → OrderedTwoBandPath) (a : ℝ)
    (k : OSFourSpace) (e f : UnitVector Spatial) : Fin 2 → ℂ :=
  let z := orderedPhotonChart k
  ![∑ v, (Real.exp (-(a*‖z.2‖)):ℂ)*(P v).spatialCurrent z.1 z.2 e.val,
    ∑ v, (Real.exp (-(a*‖z.2‖)):ℂ)*(P v).spatialCurrent (-z.1) (-z.2) f.val]

/-- The two external variations select their owners independently. They
may act on the same path, including on the same straight segment. -/
theorem external_variations (P : OrderedGraphVertices n → OrderedTwoBandPath) (a : ℝ)
    (k : OSFourSpace) (e f : UnitVector Spatial) :
    wilsonModeVariation [0,1] (fun t => Complex.exp
      (∑ i, t i * externalSource P a k e f i)) 0 =
      ∑ u, ∑ v, (OrderedGraphProbe.pair u v e f).factor P a k := by
  have h := mixed_exponential ({()} : Finset Unit) (fun _ => 1)
    (fun _ => externalSource P a k e f) [0,1] 0
  simp only [sum_singleton,one_mul,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Pi.zero_apply,zero_mul,sum_const_zero,Complex.exp_zero,mul_one] at h
  rw [h]
  simp only [externalSource,Matrix.cons_val_zero,Matrix.cons_val_one,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [mul_mul_mul_comm,←Complex.ofReal_mul,←Real.exp_add]
  unfold OrderedGraphProbe.factor
  rw [show -(a * ‖(orderedPhotonChart k).2‖) + -(a * ‖(orderedPhotonChart k).2‖) =
      -(2*a*‖(orderedPhotonChart k).2‖) by ring]

def deleted (L : Word p n) (i : Fin p) :=
  wilsonEdgeGraph (fun j : {j // j ≠ i} => src L j) (fun j => dst L j)

def proper (L : Word p n) : Prop :=
  (wilsonEdgeGraph (src L) (dst L)).Connected ∧ ∀ i, (deleted L i).Connected

/-- The formal logarithm uses occupied independent replicas, before
selecting the terms that survive every single internal deletion. -/
theorem log_selection (L : Word p n) :
    (if ∀ i, (deleted L i).Connected then
      ∑ j ∈ range (Fintype.card (OrderedGraphVertices n)), (-1:ℚ)^j/(j+1:ℚ) *
        Nat.card (WilsonReplica.occupiedCopies (src L) (dst L) (j+1))
      else 0) = if proper L then (1:ℚ) else 0 := by
  rw [WilsonReplica.source_log_multiplier]
  simp only [WilsonReplica.graph,proper]
  split_ifs <;> simp_all

def tree (L : Word p n) (hp : proper L) :
    WilsonIncidenceBasis (groundedNetworkIncidence (src L) (dst L)).row :=
  (wilson_incidence_basis_exists _ (wilson_incidence_spans _ _ _ hp.1
    (wilson_edge_graph_covered _ _))).some

theorem order_cap (L : Word p n) (hp : proper L) : n ≤ p := by
  let B := tree L hp
  have h := Module.finrank_eq_card_basis B.basis
  simp only [Module.finrank_pi,Fintype.card_fin] at h
  rw [h]
  exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)

theorem spatial_nonzero (L : Word p n) (hp : proper L) (r : OrderedGraphProbe n) (k : OSFourSpace) :
    let B := tree L hp
    ∀ᵐ q ∂Measure.pi (fun _ : B.Chord => (volume : Measure OSFourSpace)), ∀ i,
      (orderedPhotonChart (B.flow (r.injection (-k)) q i)).2 ≠ 0 :=
  WilsonIncidenceBasis.ordered_flow_spatial_ne_zero (src L) (dst L) (tree L hp)
    (fun i => deleted L i.val) (fun i => hp.2 i.val) (fun _ => wilson_edge_graph_covered _ _) _

end UV.OrderedMaxwell
