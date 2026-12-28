import UV.ZeroPeriodicError

/-! Control a simultaneous displacement in all four unit directions by separate periodic derivative estimates. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

def lineAt {E : Type} (F : V → E) (x : V) (i : Fin 4) (r : ℝ) :=
  F (x + r • (osAxis i).val)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : V → E} {n : ℕ} {A d : ℝ}

theorem grid_oscillation (hd : 0<d) (ha : 0≤A)
    (hp : ∀ x i, Function.Periodic (lineAt F x i) d)
    (hb : ∀ x i, Ladder (n+1) (lineAt F x i) A)
    (x u : V) (hu : ∀ i, ‖u i‖ ≤ d) :
    ‖F (x + u) - F x‖ ≤ 4 * A * d^(n+1) := by
  let v (i : Fin 4) := u i • (osAxis i).val
  have hv : ∑ i, v i = u := by
    ext j
    change (EuclideanSpace.proj j : V →L[ℝ] ℝ) (∑ i,v i) = _
    rw [map_sum]
    change (∑ i,v i j) = u j
    simp [v,osAxis,EuclideanSpace.single_apply]
  have aux (s : Finset (Fin 4)) :
      ‖F (x + ∑ i∈s,v i) - F x‖ ≤ s.card * (A*d^(n+1)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let z := x + ∑ j∈s, v j
      have he := oscillation hd ha (hp z i) (hb z i) 0 (u i) (by simpa using hu i)
      simp only [lineAt,zero_smul,add_zero] at he
      rw [Finset.sum_insert hi,add_comm (v i),←add_assoc,Finset.card_insert_of_notMem hi,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (A*_)]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (F z) _).trans (add_le_add he ih)
  simpa only [hv,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,mul_assoc]
    using aux Finset.univ

end UV.ChargedGrid