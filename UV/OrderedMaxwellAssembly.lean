import UV.OrderedMaxwellDelta
import UV.ContinueOrderedCurrentLogFourier

/-! From the charged source to the coefficients of the ordered expansion.
The calculations of charge and replica weights are formal order by order.
No convergence of the perturbation series in electric order is needed. -/

noncomputable section
open MeasureTheory Finset UV.SectorPlane
open scoped Classical
namespace UV.OrderedMaxwell
open OrderedTwoBandPath

variable {n p : ℕ}

open private mixed_exponential from UV.WilsonRelativeVertices

def source (P : OrderedGraphVertices n → OrderedTwoBandPath) (a q : ℝ)
    (k : OSFourSpace) (e f : UnitVector Spatial) (μ : Measure (OrderedTwoBandPath → ℝ)) (t : Fin 2 → ℂ) :=
  (∫ X, Complex.exp (-Complex.I*(q:ℂ)*(∑ i, (X (P i):ℂ))) ∂μ) *
    Complex.exp (∑ i, t i * (-Complex.I * (q:ℂ) * externalSource P a k e f i))

/-- Expansion of the differentiated Gaussian characteristic function.
Both ordered external marks are allowed to land on the same charged path.
Division by (n+1)! for path labels is independent of charge order. -/
theorem polarized_source {a : ℝ} (ha : 0<a) (P : OrderedGraphVertices n → OrderedTwoBandPath)
    (μ : Measure (OrderedTwoBandPath → ℝ))
    (hμ : IsProjectiveLimit (α := fun _ => ℝ) μ (maxwellKernel ha).family)
    (q : ℝ) (k : OSFourSpace) (e f : UnitVector Spatial) :
    HasSum (fun p : ℕ =>
      -((-1:ℂ)^p) * (q:ℂ)^(2*p+2) / (2^p*(p.factorial:ℂ)) *
        ((∑ u, ∑ v, (OrderedGraphProbe.pair u v e f).factor P a k) *
          (∑ L : Word p n, ∫ l, frequencyWeight a P L l)))
      (wilsonModeVariation [0,1] (source P a q k e f μ) 0) := by
  let W := (∫ X, Complex.exp (-Complex.I*(q:ℂ)*(∑ i, (X (P i):ℂ))) ∂μ)
  have h := mixed_exponential ({()} : Finset Unit) (fun _ => W)
    (fun _ i => -Complex.I * (q:ℂ) * externalSource P a k e f i) [0,1] 0
  have h' := mixed_exponential ({()} : Finset Unit) (fun _ => 1)
    (fun _ => externalSource P a k e f) [0,1] 0
  simp only [sum_singleton,one_mul,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Pi.zero_apply,zero_mul,sum_const_zero,Complex.exp_zero,mul_one] at h h'
  have hm := h'.symm.trans (external_variations P a k e f)
  let T := ∑ u, ∑ v, (OrderedGraphProbe.pair u v e f).factor P a k
  have hv : wilsonModeVariation [0,1] (source P a q k e f μ) 0 =
      (-(q:ℂ)^2 * T) * W := by
    refine h.trans ?_
    unfold T
    rw [←hm]
    ring_nf
    simp [Complex.I_sq]
  rw [hv]
  apply ((gaussian_pairs ha P μ hμ q).mul_left (-(q:ℂ)^2 * T)).congr
  intro s
  apply sum_congr rfl
  intro i _
  dsimp only [T]
  rw [pow_add]
  ring

/-- The ordinary replica multiplicity and the path, photon and Fourier
weights give the exact normalized routed amplitude. This equality holds for
every choice of individual basepoints. The prefactor (2π)^(4n) comes from
the n relative-position deltas, as proved in `delta`. -/
theorem coefficient (L : Word p n) (hp : proper L) (r : OrderedGraphProbe n)
    (m σ g a : ℝ) (k : OSFourSpace) (N : OrderedGraphVertices n → ℕ)
    (d : OrderedGraphHops N) (q : (tree L hp).Chord → OSFourSpace)
    (x : OrderedGraphVertices n → OSFourSpace) :
    let P := fun v => (returnPath (d v)).translate (orderedPhotonChart (x v))
    let B := tree L hp
    (((∑ j ∈ range (Fintype.card (OrderedGraphVertices n)), (-1:ℚ)^j/(j+1:ℚ) *
        Nat.card (WilsonReplica.occupiedCopies (src L) (dst L) (j+1)) : ℚ):ℂ)) *
      ((-1:ℂ)^p / (2^p * (p.factorial:ℂ))) / ((n+1).factorial:ℂ) *
      (∏ v, orderedHopLogWord m σ g (fun _ _ _ => 0) (d v)) *
      (((2*Real.pi)^(4*n):ℝ):ℂ) *
      (r.factor P a k * frequencyWeight a P L (B.flow (r.injection (-k)) q)) =
      symmetry (diagram L hp) * joint (src L) (dst L) B (channels L) r m σ g a k N (d,q) := by
  intro P B
  have h := log_selection L
  rw [if_pos hp.2,if_pos hp] at h
  rw [h,Rat.cast_one]
  have hR := routed_contraction L hp r (fun v => returnPath (d v)) a k q x
  dsimp only [P,B]
  rw [hR]
  have hw := congrArg (fun u : ℝ => (u:ℂ)) (weight L hp)
  simp only [Complex.ofReal_mul,Complex.ofReal_pow] at hw ⊢
  simp only [symmetry,diagram,joint]
  rw [←hw]
  ring

/-- The three conclusions of the ordered bound, using the neutral source
and the proper (connected and bridge-free) graph selection. The integer p
counts internal photons. Vacuum order is 2p, polarization order 2p+2. -/
theorem ordered_maxwell {m σ g a : ℝ} (hσ : 0<σ) (hg : 2*|g|<m) (ha : 0<a) :
    (∀ (q : ℝ) (xs : List ElectricMark),
      let S := neutralMatterSeries hσ hg
      let F := fun n (d : Fin n → OrderedHopStep) =>
        ((-Complex.I*(q:ℂ))^xs.length *
          (xs.map (fun j => (Real.exp (-a*‖j.momentum‖):ℂ)*j.current (returnPath d))).prod) *
          orderedHopLogWord m σ g (fun _ _ _ => 0) d
      mixedVariation (xs.map fun j => j.tests a) (S.logarithm q) 0 = ∑' n, ∫ d, F n d ∧
        (∀ n, Integrable (F n)) ∧ Summable (fun n => ∫ d, ‖F n d‖)) ∧
    (∀ (p : ℕ) (d : Diagram p) (r : OrderedGraphProbe d.val.1.val) (k : OSFourSpace),
      let F := amplitude d r m σ g a k
      (∀ N, Integrable (F N)) ∧ Summable (fun N => ∫ z, ‖F N z‖) ∧ Summable (fun N => ∫ z, F N z)) ∧
    (∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : OSFourSpace) (e f : UnitVector Spatial),
      ‖polarizationOrder p m σ g a e f k‖ ≤
        C * ((orderedPhotonChart k).1^2 + ‖(orderedPhotonChart k).2‖^2)) := by
  refine ⟨?_,fun _ => graph_absolute hσ hg ha,fun p => two_point_order_soft p hσ hg ha⟩
  intro q xs S F
  have hz (n : ℕ) : backgroundPhases q (S.φ n) 0 = (fun _ _ _ => 0) := by
    funext j s d
    simp [S,neutralMatterSeries,backgroundPhases,stepConnection]
  have ht := S.marked_logarithm q ha.le xs 0
  have hs := S.marked_logarithm_absolute q ha.le xs 0
  simp only [hz] at ht hs
  exact ⟨ht,hs⟩

end UV.OrderedMaxwell
