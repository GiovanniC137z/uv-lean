import UV.CTTorusSewSections

/-! At every finite Fourier restriction, the two signed measured factors
of each photon come from the actual directions differentiating the charged
inverse and logarithm. All original denominators are unmodified. -/
noncomputable section
open MeasureTheory Filter Finset
namespace UV.SectorPlane.CTSew
variable {P K ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype ι] [DecidableEq ι] [DecidableEq K]
    {J C O : Type*} [Fintype J] [Fintype C] [Fintype O] {n : ℕ} {v₀ : ℝ}
    (c : GradedGaugeCutoff v₀)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine)
    (A : C → CTRootedSource (GradedChordSpace J) P K) (k : C → K)
    (B : O → CTRootedSource (GradedChordSpace J) P K) (e : O → CTExternal ι (GradedChordSpace J) P K)
    (x : C → List (Mark P (Edge n J))) (y : O → List (Mark P (Edge n J)))

def sewn (M : GradedMatterModel ι) (a : ℝ) (S : Finset K) :=
  let f := factors c M.spacing a src dst u v b tree chord
  UV.wilsonJointFactors (fun q => covariance M.spacing src dst u v b tree chord q *
    ∏ i, ((B i).action M.rooted).openSection
      (tagged (e i) ((y i).map (direction (f q)))) S q)
    (fun i q => ((A i).action M.rooted).closedSection ((x i).map (direction (f q))) (k i) S q)

theorem identity (M : GradedMatterModel ι) (a : ℝ) (S : Finset K) (h : allEnds x y) :
    sewn c src dst u v b tree chord A k B e x y M a S =
      ctSectionGraph c src dst u v b tree chord A (fun i => (x i).map Prod.snd)
        k B (fun i => tagged (e i) ((y i).map Prod.snd)) M a S := by
  funext z
  simp only [sewn,ctSectionGraph,UV.wilsonJointFactors,closed,opened,prod_mul_distrib,
    line_product,← end_product h,Complex.ofReal_mul,Complex.ofReal_prod]
  ring

theorem converges [Nonempty ι] (M : GradedMatterModel ι) (hv : 0<v₀) {a : ℝ} (ha : 0<a)
    (h : allEnds x y) :
    let F := ctTorusGraph M c a src dst u v b tree chord (fun i => (A i).action M.rooted)
      (fun i => (x i).map Prod.snd) k
      (fun i => ((B i).action M.rooted).openRow (tagged (e i) ((y i).map Prod.snd)))
    (∀ᶠ S in atTop, sewn c src dst u v b tree chord A k B e x y M a S = F) ∧
    Integrable F ((Measure.pi fun _ : J => orderedTorusTransferMeasure).prod
      (Measure.pi fun _ : C => gradedChargedMeasure)) := by
  intro F
  have r := ct_gauged_graphs c src dst u v b tree chord A (fun i => (x i).map Prod.snd)
    k B (fun i => tagged (e i) ((y i).map Prod.snd)) M hv ha
  exact ⟨r.1.mono fun S hs => (identity c src dst u v b tree chord A k B e x y M a S h).trans hs,r.2⟩

end UV.SectorPlane.CTSew
