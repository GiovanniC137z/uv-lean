import UV.CTObserved
import UV.CTRootedVaryLinear

/-! A finite superposition of bounded observations can be made at
each internal incidence, including repeated and coincident transfers. -/
noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]

namespace CTRootedSource
variable (U : CTRootedSource Q P K) (H : RootedHopping ι) {m : ℝ}

theorem observed_words (hm : 0 < m) {r : Q → ℝ} (hr : Measurable r)
    (hI : ∀ s, r s ∈ Set.Icc (0:ℝ) 1) (k : K) (X : ThinCurrentPlane)
    (us : List (Q → P)) (h : ∀ f ∈ us, CTObserved f) (l : List P) :
    CTCombination (ctLoop H m r)
      (fun s x => U.bareCoefficient H m (l ++ us.map (fun f => f s)) k X s x (r s)) := by
  induction us generalizing l with
  | nil => simpa using U.bare_words H hm hr hI l k X
  | cons u us ih =>
    have hu := h u (List.mem_cons_self ..)
    have tail := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    clear ih h
    simp only [List.map_cons]
    induction hu with
    | fixed v => simpa using tail (l ++ [v])
    | @mix v w a b ha hb _ _ h₁ h₂ =>
      simp only [fun s x => U.bare_linear H hm k X s x (hI s) l
        (us.map (fun f => f s)) (v s) (w s) (a s) (b s)]
      exact (h₁.reals ha).add (h₂.reals hb)

end CTRootedSource
end UV.SectorPlane
