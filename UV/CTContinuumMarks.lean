import UV.CTTorusSewSections
import UV.CTPacketCharged

/-! Move the measured factors from labelled photon occurrences to the
continuum lines. A common finite section computes both versions of each
charged component, even when a factor vanishes. -/
noncomputable section

namespace UV.SectorPlane.CTSew

variable {Q P ι K E : Type*} [MeasurableSpace Q] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [Fintype ι] [DecidableEq ι] [DecidableEq K]

/-- The reduced endpoint phases and the open inverse are differentiated
together. The root, bra and ket stay fixed. -/
theorem open_scaled {M : GradedMatterModel ι} (A : CTAction M.rooted Q P K)
    (e : CTExternal ι Q P K) (l : List (Mark P E)) (f : E × Bool → ℝ) (s : Q) :
    A.openRow (tagged e (l.map (direction f))) s =
      (scale f l : ℂ) * A.openRow (tagged e (l.map Prod.snd)) s := by
  obtain ⟨S, hp, hn⟩ := ((A.open_sections (tagged e (l.map (direction f)))).and
    (A.open_sections (tagged e (l.map Prod.snd)))).exists
  rw [← hp, ← hn]
  exact opened A e S l f s

/-- The closed identity is pointwise in the continuum momentum and in
the hopping parameter throughout the closed unit interval. -/
theorem closed_scaled (M : GradedMatterModel ι) (A : CTRootedSource Q P K) (k : K)
    (X : ThinCurrentPlane) (s : Q) (x : RootMomentum) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (l : List (Mark P E)) (f : E × Bool → ℝ) :
    A.bareCoefficient M.rooted M.mass (l.map (direction f)) k X s x r =
      (scale f l : ℂ) * A.bareCoefficient M.rooted M.mass (l.map Prod.snd) k X s x r := by
  obtain ⟨S, hp, hn⟩ := ((A.prepared_coefficient M.rooted M.mass_pos (l.map (direction f)) k).and
    (A.prepared_coefficient M.rooted M.mass_pos (l.map Prod.snd) k)).exists
  rw [← (hp.2 hp.1 X s x).1 r hr, ← (hn.2 hp.1 X s x).1 r hr,
    CTRootedSource.finiteCoefficient, dif_pos hp.1,
    CTRootedSource.finiteCoefficient, dif_pos hp.1, jet, Complex.real_smul]

end UV.SectorPlane.CTSew
