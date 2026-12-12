import UV.CTTorusSewFields

/-! Joint convergence for the measured finite-order coefficient. The
endpoint phase is the actual measured primitive. Its signed momentum
and incidence are fixed as part of the graph data. -/
noncomputable section
open MeasureTheory Filter Finset
namespace UV.SectorPlane.CTSew
variable {X K ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι] [DecidableEq K]
    {J C O : Type*} [Fintype J] [Fintype C] [Fintype O] {n : ℕ} {v₀ : ℝ}
    (c : GradedGaugeCutoff v₀)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine)

variable (A : C → CTRootedSource (GradedChordSpace J) (Input (Edge n J) X) K) (k : C → K)
    (B : O → CTRootedSource (GradedChordSpace J) (Input (Edge n J) X) K) (e : O → CTExternal ι (GradedChordSpace J) (Input (Edge n J) X) K)
    (x : C → List (Port (Edge n J) X × ℂ)) (y : O → List (Port (Edge n J) X × ℂ))

def physicalGraph (M : GradedMatterModel ι) (a : ℝ) (S : Finset K) :=
  let f := factors c M.spacing a src dst u v b tree chord
  UV.wilsonJointFactors (fun q => covariance M.spacing src dst u v b tree chord q *
    ∏ i, physicalOpen (X:=X) (E:=Edge n J) (M:=M) ((B i).action M.rooted) (e i) S (y i) c a (f q) q)
    (fun i q => physicalClosed (X:=X) (E:=Edge n J) (M:=M) ((A i).action M.rooted) S (x i) (f q) (k i) q)

theorem physical_eq (M : GradedMatterModel ι) (a : ℝ) (S : Finset K)
    (h : ∀ i,wired M.spacing (label tree chord) (fun p q => flow src dst u v b q p) (e i).ends) :
    physicalGraph c src dst u v b tree chord A k B e x y M a S =
      sewn (P:=Input (Edge n J) X) c src dst u v b tree chord A k B e
        (fun i => (x i).map portMark) (fun i => (y i).map portMark) M a S := by
  have op (i q) := open_eq ((B i).action M.rooted) (e i) S (y i) c a
    (label tree chord) (fun p z => flow src dst u v b z p) (h i) q
  funext z
  unfold physicalGraph sewn UV.wilsonJointFactors
  dsimp only
  simp only [closed_eq]
  apply congrArg (· * _)
  apply congrArg (_ * ·)
  exact prod_congr rfl (fun i _ => op i z.1)

theorem joint [Nonempty ι] (M : GradedMatterModel ι) (hv : 0<v₀) {a : ℝ} (ha : 0<a)
    (h : ∀ i,wired M.spacing (label tree chord) (fun p q => flow src dst u v b q p) (e i).ends)
    (ends : allEnds (fun i => (x i).map portMark) (fun i => (y i).map portMark)) :
    let x' := fun i => ((x i).map portMark).map Prod.snd
    let e' := fun i => tagged (e i) (((y i).map portMark).map Prod.snd)
    let F := ctTorusGraph M c a src dst u v b tree chord (fun i => (A i).action M.rooted) x' k
      (fun i => ((B i).action M.rooted).openRow (e' i))
    (∀ S,physicalGraph c src dst u v b tree chord A k B e x y M a S =
      ctSectionGraph c src dst u v b tree chord A x' k B e' M a S) ∧
    (∀ᶠ S : Finset K in atTop, physicalGraph c src dst u v b tree chord A k B e x y M a S = F) ∧
    Integrable F ((Measure.pi fun _ : J => orderedTorusTransferMeasure).prod
      (Measure.pi fun _ : C => gradedChargedMeasure)) := by
  intro x' e' F
  have eq := physical_eq c src dst u v b tree chord A k B e x y M a
  have r := converges c src dst u v b tree chord A k B e _ _ M hv ha ends
  exact ⟨fun S => (eq S h).trans (identity c src dst u v b tree chord A k B e _ _ M a S ends),
    r.1.mono (fun S hs => (eq S h).trans hs),r.2⟩

end UV.SectorPlane.CTSew
