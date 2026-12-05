import UV.NextThermalPairMagneticEdge
import UV.ThermalPairSharpPhotonAssignments

/-! Group every sharp oscillator assignment on its original positional
Bose pairing. Both time orderings occur inside each grouped magnetic
line, before the absolutely convergent Fourier representation is used. -/

noncomputable section
open Classical
namespace UV.ThermalPair.PhotonTrace
open UV.FermionWick
open scoped NNReal

def photonPositionMatchings (n : ℕ) := matchings n (CARTrace.singles (List.ofFn (fun i : Fin n => i)))

def positionSharpWick {n : ℕ} (β d : ℝ) (a : Fin n → MaxwellMode) (τ : Fin n → ℝ≥0)
    (b : Fin n → Bool) : ℂ :=
  (∏ i,heatPhase d (b i,a i) (τ i))*
    wickValue β d n (List.ofFn (fun i => (b i,a i)))

def positionRealWick {n : ℕ} (β d r : ℝ) (a : Fin n → MaxwellMode) (τ : Fin n → ℝ≥0) : ℂ :=
  (∏ i,(magneticAmplitude d r (a i):ℂ))*∑ b : Fin n → Bool,positionSharpWick β d a τ b

private theorem unsigned_amplitude_prod {α : Type*} (C : α → α → ℂ) (es : List (Edge α)) :
    unsignedAmplitude C es=∏ e : Fin es.length,C (es.get e).first (es.get e).second := by
  unfold unsignedAmplitude
  conv_lhs => rw [←List.ofFn_get es,List.map_ofFn,List.prod_ofFn]
  rfl

private theorem sum_list_finite {α S : Type*} [Fintype S] (l : List α) (F : S → α → ℂ) :
    (∑ s,(l.map (F s)).sum)=(l.map (fun x => ∑ s,F s x)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Finset.sum_add_distrib,ih]

/-- Each positional color assignment has the exact original thermal
Wick value with one Euclidean phase allocated to each edge. -/
theorem position_sharp_wick_matchings {n : ℕ} (β d : ℝ) (a : Fin n → MaxwellMode)
    (τ : Fin n → ℝ≥0) (b : Fin n → Bool) :
    positionSharpWick β d a τ b=
      ((photonPositionMatchings n).map (unsignedAmplitude (fun i j =>
        timedContraction β d ((b i,a i),τ i) ((b j,a j),τ j)))).sum := by
  have h := wick_labelled_matchings β d (fun i => (b i,a i)) n (List.ofFn (fun i : Fin n => i))
  simp only [List.map_ofFn,Function.comp_def] at h
  unfold positionSharpWick
  rw [h,←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro es hes
  have hf := unsigned_matching_phases (fun i => heatPhase d (b i,a i) (τ i))
    (fun i j => thermalContraction β d (b i,a i) (b j,a j)) n
    (List.ofFn (fun i : Fin n => i)) es hes
  simpa only [List.map_ofFn,List.prod_ofFn,Function.comp_def] using hf.symm

/-- This is the full finite source assignment sum, grouped into real
photon pairs. No directed sharp line is discarded or Fourier-summed on
its own. -/
theorem position_real_wick_grouped {n : ℕ} (β d r : ℝ) (a : Fin n → MaxwellMode)
    (τ : Fin n → ℝ≥0) :
    positionRealWick β d r a τ=
      ((photonPositionMatchings n).map (fun es => ∏ e : Fin es.length,
        ((magneticAmplitude d r (a (es.get e).first):ℂ)*
          (magneticAmplitude d r (a (es.get e).second):ℂ))*
          (∑ b : Bool,∑ c : Bool,timedContraction β d
            ((b,a (es.get e).first),τ (es.get e).first)
            ((c,a (es.get e).second),τ (es.get e).second)))).sum := by
  unfold positionRealWick
  simp_rw [position_sharp_wick_matchings]
  rw [sum_list_finite,←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro es hes
  have hm : es∈matchings n (CARTrace.singles (List.ofFn (fun i : Fin n => i))) := hes
  have hcol := matching_color_sum es hm (fun i j b c =>
    timedContraction β d ((b,a i),τ i) ((c,a j),τ j))
  simp_rw [unsigned_amplitude_prod]
  rw [hcol]
  let C := fun i j => ∑ b : Bool,∑ c : Bool,timedContraction β d ((b,a i),τ i) ((c,a j),τ j)
  have hf := unsigned_matching_phases (fun i => (magneticAmplitude d r (a i):ℂ)) C n
    (List.ofFn (fun i : Fin n => i)) es hm
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_def] at hf
  simp only [unsigned_amplitude_prod] at hf
  exact hf.symm

/-- Remaining physical time at a vertex, defined from the original gaps. -/
def remainingTime : (n : ℕ) → (Fin n → ℝ≥0) → Fin n → ℝ≥0
  | 0,_,i => Fin.elim0 i
  | n+1,u,i => Fin.cons (α := fun _ : Fin (n+1) => ℝ≥0)
      (∑ j : Fin (n+1),u j) (remainingTime n (fun j => u j.succ)) i

theorem stamp_colored_word {n : ℕ} (a : Fin n → MaxwellMode) (u : Fin n → ℝ≥0)
    (b : Fin n → Bool) :
    stamp (List.ofFn (fun i => ((b i,a i),u i)))=
      List.ofFn (fun i => ((b i,a i),remainingTime n u i)) := by
  induction n with
  | zero => simp [stamp]
  | succ n ih =>
    rw [List.ofFn_succ,stamp,ih]
    rw [List.ofFn_succ]
    simp only [List.cons.injEq,Prod.mk.injEq,true_and]
    constructor
    · simp [duration,List.map_ofFn,List.sum_ofFn,remainingTime,Fin.sum_univ_succ]
    · rfl

theorem colored_word_phased_wick {n : ℕ} (β d : ℝ) (a : Fin n → MaxwellMode)
    (u : Fin n → ℝ≥0) (b : Fin n → Bool) :
    phases d (List.ofFn (fun i => ((b i,a i),u i)))*
      wickValue β d n (List.ofFn (fun i => (b i,a i)))=
      positionSharpWick β d a (remainingTime n u) b := by
  unfold positionSharpWick
  congr 1
  rw [←stamp_phases,stamp_colored_word]
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_def]

/-- The positional grouping is the actual real source readout at its
original heat gaps, with the same physical remaining times. -/
theorem readout_wick_position {n : ℕ} (β d r : ℝ) (a : Fin n → MaxwellMode)
    (u : Fin n → ℝ≥0) :
    readoutWick β d r (List.ofFn (fun i => (a i,u i)))=
      positionRealWick β d r a (remainingTime n u) := by
  rw [readoutWick,sharpWords_assignment_sum]
  unfold positionRealWick
  have hscale : (readoutScale d r (List.ofFn (fun i => (a i,u i))):ℂ)=
      ∏ i,(magneticAmplitude d r (a i):ℂ) := by
    simp [readoutScale,List.map_ofFn,List.prod_ofFn]
  rw [hscale]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  simp only [sharpAssignment,List.length_ofFn,List.map_ofFn,Function.comp_def]
  exact colored_word_phased_wick β d a u b

/-- Complete finite positional Wick grouping for the original magnetic
readout, before its physical two-point kernels are Fourier transformed. -/
theorem readout_wick_grouped {n : ℕ} (β d r : ℝ) (a : Fin n → MaxwellMode)
    (u : Fin n → ℝ≥0) :
    readoutWick β d r (List.ofFn (fun i => (a i,u i)))=
      ((photonPositionMatchings n).map (fun es => ∏ e : Fin es.length,
        ((magneticAmplitude d r (a (es.get e).first):ℂ)*
          (magneticAmplitude d r (a (es.get e).second):ℂ))*
          (∑ b : Bool,∑ c : Bool,timedContraction β d
            ((b,a (es.get e).first),remainingTime n u (es.get e).first)
            ((c,a (es.get e).second),remainingTime n u (es.get e).second)))).sum := by
  rw [readout_wick_position,position_real_wick_grouped]

end UV.ThermalPair.PhotonTrace
