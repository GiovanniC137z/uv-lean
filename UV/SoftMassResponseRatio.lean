import UV.SoftMassResponseDeterminant

/-! Identification with the normalized determinant before amputation. -/
noncomputable section
namespace UV.SoftMass
open Matrix MeasureTheory Real

def logPair {κ : Type} [Fintype κ] [DecidableEq κ]
    (D E A B : Matrix κ κ ℂ) (s t : ℂ) :=
  -Complex.log ((fromBlocks D (s • A) (t • B) E).det/(D.det*E.det))

private theorem normalized {κ : Type} [Fintype κ] [DecidableEq κ]
    {D E S T : Matrix κ κ ℂ} (h : D*S = 1) (g : E*T = 1)
    (A B : Matrix κ κ ℂ) (s t : ℂ) :
    logPair D E A B s t =
      blockLog (S*A) (T*B) s t := by
  have hn : D.det ≠ 0 := left_ne_zero_of_mul_eq_one (b:=S.det) (by rw [←det_mul,h,det_one])
  have gn : E.det ≠ 0 := left_ne_zero_of_mul_eq_one (b:=T.det) (by rw [←det_mul,g,det_one])
  have eq : fromBlocks D (s • A) (t • B) E =
      fromBlocks D 0 0 E * fromBlocks 1 (s • (S*A)) (t • (T*B)) 1 := by
    rw [fromBlocks_multiply]
    simp only [zero_mul,smul_zero,add_zero,zero_add,mul_one,mul_smul_comm,←mul_assoc,h,g,one_mul]
  rw [logPair,eq,det_mul,det_fromBlocks_zero₂₁,mul_div_cancel_left₀ _ (mul_ne_zero hn gn)]
  rfl

def signedRatio (L m e : ℝ) (i : Fin 4) (Q k : DiracMomentum) (s t : ℂ) :=
  logPair (freeDiracSymbol m k) (freeDiracSymbol m (k+Q)) (mark L e i k (k+Q))
    (mark L e i (k+Q) k) s t

theorem ratio_mixed {m : ℝ} (hm : 0<m) (L e : ℝ) (i : Fin 4) (Q k : DiracMomentum) :
    deriv (fun s => deriv (signedRatio L m e i Q k s) 0) 0 / ((2*π)^4:ℝ) =
      density L m e i Q k := by
  have h (s : ℂ) : signedRatio L m e i Q k s =
      blockLog (freeDiracPropagator m k * mark L e i k (k+Q))
        (freeDiracPropagator m (k+Q) * mark L e i (k+Q) k) s := by
    funext t
    exact normalized (freeDiracSymbol_mul_propagator hm k)
      (freeDiracSymbol_mul_propagator hm (k+Q)) (mark L e i k (k+Q)) (mark L e i (k+Q) k) s t
  simp_rw [h]
  exact mixed_density _ _ _ _ _ _

end UV.SoftMass
