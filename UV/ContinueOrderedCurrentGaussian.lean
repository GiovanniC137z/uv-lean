import UV.ContinueOrderedCurrentRealSewing
import UV.ContinueOSPositiveWick

/-! The complete Gaussian Maxwell field indexed by the charged paths. A
recursive enumeration retains every labelled Wick partner and both choices
of photon channel. Its line products use the complex Fourier numerators. -/

noncomputable section

open MeasureTheory Finset Matrix

namespace UV.SectorPlane.OrderedTwoBandPath

def maxwellKernel {a : ℝ} (ha : 0 < a) : OSPositiveCovariance OrderedTwoBandPath where
  entry P R := transverseCovariance a P R + coulombCovariance a P R
  pos paths := (transverse_covariance_posSemidef paths ha).add (coulomb_posSemidef paths ha)

theorem maxwell_gaussian_law {a : ℝ} (ha : 0 < a) :
    ∃! μ : Measure (OrderedTwoBandPath → ℝ), IsProjectiveLimit (α := fun _ => ℝ) μ (maxwellKernel ha).family := by
  letI : Inhabited OrderedTwoBandPath := ⟨⟨0,0,0,rfl,rfl⟩⟩
  exact osPositiveGaussianProcess _

abbrev PhotonPair (ι : Type*) := OrderedPhotonKind × ι × ι

/-- Positions, including distinct occurrences with equal values, are paired.
Each partner and polarization choice is counted once by the recursion. -/
def labelledPairings {ι : Type*} : ℕ → List ι → List (List (PhotonPair ι))
  | 0, xs => if xs.isEmpty then [[]] else []
  | _+1, [] => [[]]
  | n+1, i::xs => (xs.zipIdx 0).flatMap fun (j,k) =>
    (labelledPairings n (xs.eraseIdx k)).map (List.cons (.transverse,i,j)) ++
    (labelledPairings n (xs.eraseIdx k)).map (List.cons (.coulomb,i,j))

private theorem flatMap_sum {ι β S : Type*} [AddMonoid S] (xs : List ι) (f : ι → List β) (g : β → S) :
    ((xs.flatMap f).map g).sum = (xs.map fun i => ((f i).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [ih]

def pairingWeight {ι : Type*} (K : OrderedPhotonKind → ι → ι → ℝ) (edges : List (PhotonPair ι)) : ℝ :=
  (edges.map fun e => K e.1 e.2.1 e.2.2).prod

theorem wick_labelled_pairings {ι : Type*} (K : OrderedPhotonKind → ι → ι → ℝ) (n : ℕ) (xs : List ι) :
    osWickMoment (fun i j => K .transverse i j+K .coulomb i j) n xs =
      ((labelledPairings n xs).map (pairingWeight K)).sum := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [osWickMoment,labelledPairings,pairingWeight]
  | succ n ih =>
    cases xs with
    | nil => simp [osWickMoment,labelledPairings,pairingWeight]
    | cons i xs =>
      simp only [osWickMoment,labelledPairings,flatMap_sum]
      congr 1
      apply List.map_congr_left
      intro p _
      rcases p with ⟨j,k⟩
      simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def]
      simp only [pairingWeight,List.map_cons,List.prod_cons,List.sum_map_mul_left]
      rw [ih,add_mul]
      rfl

/-- The joint moment includes the instantaneous self-contractions of one path
and the full transverse projector. No distinctness assumption is imposed on P. -/
theorem maxwell_wick_pairings {ι : Type} {a : ℝ} (ha : 0 < a)
    (μ : Measure (OrderedTwoBandPath → ℝ))
    (hμ : IsProjectiveLimit (α := fun _ => ℝ) μ (maxwellKernel ha).family)
    (P : ι → OrderedTwoBandPath) (xs : List ι) :
    Integrable (osMonomial (fun i z => z (P i)) xs) μ ∧
      (∫ z, osMonomial (fun i z => z (P i)) xs z ∂μ) =
        ((labelledPairings xs.length xs).map
          (pairingWeight (fun kind i j => photonCovariance kind a (P i) (P j)))).sum := by
  have hw := (osPositiveProcess_wick (maxwellKernel ha) μ hμ).reindex P
  refine ⟨hw.integrable xs, (hw.moment xs.length xs (by omega)).trans ?_⟩
  exact wick_labelled_pairings (fun kind i j => photonCovariance kind a (P i) (P j)) _ xs

/-- Before the vertex-position integrals impose momentum conservation,
each pair carries its own independent four-momentum and Fourier measure. -/
def momentumPairing {ι : Type*} (a : ℝ) (P : ι → OrderedTwoBandPath) (es : List (PhotonPair ι)) : ℂ :=
  ∫ z : Fin es.length → ℝ × Spatial, ∏ i,
    (((2*Real.pi)^(-4:ℤ):ℝ):ℂ) * (es.get i).1.sewn a (P (es.get i).2.1) (P (es.get i).2.2) (z i)

theorem pairing_weight_fourier {ι : Type*} {a : ℝ} (ha : 0 < a)
    (P : ι → OrderedTwoBandPath) (es : List (PhotonPair ι)) :
    (pairingWeight (fun kind i j => photonCovariance kind a (P i) (P j)) es : ℂ) = momentumPairing a P es := by
  let f := fun e : PhotonPair ι => photonCovariance e.1 a (P e.2.1) (P e.2.2)
  have hmap : es.map f = List.ofFn (fun i => f (es.get i)) := by
    change es.map f = List.ofFn (f ∘ es.get)
    rw [←List.map_ofFn, List.ofFn_get]
  change (((es.map f).prod : ℝ) : ℂ) = _
  rw [hmap,Fin.prod_ofFn,Complex.ofReal_prod,momentumPairing,integral_fintype_prod_volume_eq_prod
    (fun (i : Fin es.length) (z : ℝ × Spatial) => (((2*Real.pi)^(-4:ℤ):ℝ):ℂ) *
      (es.get i).1.sewn a (P (es.get i).2.1) (P (es.get i).2.2) z)]
  apply prod_congr rfl
  intro i _
  rw [integral_const_mul]
  exact photon_frequency_covariance _ _ _ ha

/-- Each term is the Fourier integral with one factor of (2π)⁻⁴ per
internal line, including repeated endpoints and instantaneous self-terms. -/
theorem maxwell_wick_fourier {ι : Type} {a : ℝ} (ha : 0 < a)
    (μ : Measure (OrderedTwoBandPath → ℝ))
    (hμ : IsProjectiveLimit (α := fun _ => ℝ) μ (maxwellKernel ha).family)
    (P : ι → OrderedTwoBandPath) (xs : List ι) :
    ((∫ z, osMonomial (fun i z => z (P i)) xs z ∂μ : ℝ):ℂ) =
      ((labelledPairings xs.length xs).map (momentumPairing a P)).sum := by
  rw [(maxwell_wick_pairings ha μ hμ P xs).2]
  induction (labelledPairings xs.length xs) with
  | nil => simp
  | cons es L ih => simp only [List.map_cons,List.sum_cons,Complex.ofReal_add,ih,pairing_weight_fourier ha]

end UV.SectorPlane.OrderedTwoBandPath
