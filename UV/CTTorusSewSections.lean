import UV.CTTorusSewLines
import UV.CTTorusSewMarks

/-! Pass the measured factors from each differentiated line to its
labelled photon incidences before taking absolute values. -/
noncomputable section
open MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexInnerProductSpace
namespace UV.SectorPlane.CTSew

variable {P Q E K ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace Q] [Fintype ι] [DecidableEq ι] [DecidableEq K]
  {M : GradedMatterModel ι} (A : CTAction M.rooted Q P K)
  (e : CTExternal ι Q P K) (S : Finset K) (l : List (Mark P E)) (f : E × Bool → ℝ)

def tagged (vs : List P) : CTExternal ι Q P K := {e with labels := vs}

theorem closed (k : K) (s : Q) (x : GradedChargedLoop) :
    A.closedSection (l.map (direction f)) k S s x =
      (scale f l:ℂ) * A.closedSection (l.map Prod.snd) k S s x := by
  by_cases h : k∈S
  · simp only [CTAction.closedSection,dif_pos h,jet,Complex.real_smul]
  · simp [CTAction.closedSection,h]

theorem opened (s : Q) :
    A.openSection (tagged e (l.map (direction f))) S s =
      (scale f l:ℂ) * A.openSection (tagged e (l.map Prod.snd)) S s := by
  by_cases h : e.row∈S
  · by_cases j : e.column∈S
    · have r (z : ℝ) (N : Matrix (ι×↥S) (ι×↥S) ℂ) (i k : ↥S) :
          ctBlock (z • N) i k=(z:ℂ) • ctBlock N i k := by
        ext a b
        simp [ctBlock,Complex.real_smul]
      simp only [tagged,CTAction.openSection,dif_pos h,dif_pos j,jet,r,map_smul,
        ContinuousLinearMap.smul_apply,inner_smul_right]
    · simp [CTAction.openSection,tagged,j]
  · simp [CTAction.openSection,tagged,h]

end UV.SectorPlane.CTSew
