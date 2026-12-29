import UV.HeatLinkContactSource
import UV.HeatLinkContactBook

/-! Rescale directional costs by σ⁻⁵. Once one contact is paid for, all further contacts on the same chord fit the available budget when σ ≤ 1. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
open UV.CriticalWilson UV.CellSpectrum
variable {D : ChordFrame} {σ : ℝ} (hs : 0 < σ) (m e : ℝ)
variable {N : ℕ} {J : ℝ}

def rate {b : Frame} (σ e : ℝ) (B : Connection b) := size e B/σ^5

include hs in
theorem rate_nn {b : Frame} (B : Connection b) : 0 ≤ rate σ e B :=
  div_nonneg (size_nn e B) (by positivity)

theorem rates {b : Frame} (S : List (Connection b)) :
    (S.map (rate σ e)).prod = scale e S / σ^(5*S.length) := by
  induction S with
  | nil => simp [scale]
  | cons B S h =>
    rw [List.map_cons,List.prod_cons,h,rate,show scale e (B::S) = size e B*scale e S from rfl,
      List.length_cons,Nat.mul_succ,pow_add]
    ring

def Bounded (D : ChordFrame) (hs : 0<σ) (m e : ℝ) (N : ℕ) (J : ℝ) :=
  ∀ S : List (Connection D.basis), S.length ≤ N → ∀ x,
    ‖source D hs m e S x‖ ≤ J*scale e S*σ^S.length/σ^3

theorem common (D : ChordFrame) (N : ℕ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ {σ : ℝ} (hs : 0<σ), σ≤1 → ∀ e, Bounded D hs m e N J := by
  obtain ⟨L,n,a⟩ := source_bound D m
  refine ⟨L*price (N+1),mul_nonneg n (price_pos _).le,?_⟩
  intro σ hs h1 e S l x
  have c : price (S.length+1) ≤ price (N+1) := by
    have u := Nat.factorial_le (Nat.succ_le_succ l)
    unfold price
    gcongr
  apply (a hs h1 e S x).trans
  have := scale_nn e S
  gcongr

theorem advance (u : σ ≤ 1) (j : 0 ≤ J) (a : Bounded D hs m e N J)
    (k : ℕ) (S : List (Connection D.basis)) (l : k+S.length ≤ N) :
    Book (rate σ e) k (fun _ => J*scale e S*σ^S.length/σ^3) (source D hs m e S) := by
  induction k generalizing S with
  | zero => exact a S (by omega)
  | succ k ih =>
    refine ⟨a S (by omega),fun B => ⟨(source_next D hs m e S B).2,?_⟩⟩
    rw [(source_next D hs m e S B).1]
    apply (ih (B::S) (by simp only [List.length_cons];omega)).mono (rate_nn hs e)
    intro x
    rw [show scale e (B::S) = size e B*scale e S from rfl,List.length_cons,pow_succ,rate]
    have v : σ ≤ 1/σ^5 := by
      rw [le_div_iff₀ (by positivity),←pow_succ']
      exact pow_le_one₀ hs.le u
    apply le_trans (b:=J*(size e B*scale e S)*(σ^S.length*(1/σ^5))/σ^3)
    · have := scale_nn e S
      have := size_nn e B
      gcongr
    · exact le_of_eq (by ring)


end UV.SlabPhoton.Contact
