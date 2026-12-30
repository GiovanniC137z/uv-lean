import UV.PairPlaneMixedOrdering

/-! Clifford splitting of the linear vertex. The contact is ordered and contributes only in the false branch. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def axis (a : Axes n) : Block n → UnitPol
  | .inl i => a i
  | .inr _ => osAxis 0

def axes (a : Axes n) (v : Word j n) : Pol j :=
  Fin.snoc (fun i => axis a (v i)) (osAxis 0)

def spinAtom (a : Axes n) (q : Wave n) : Block n → Bool → DiracMatrix
  | .inl _, false => (2 : ℂ) • (1 : DiracMatrix)
  | .inl i, true => diracSlash (a i).val * diracSlash (q i)
  | .inr (i,l), false => diracSlash (a i).val * diracSlash (a l).val
  | .inr _, true => 0

theorem symbol_split (a : Axes n) (q : Wave n) (k : Momentum) (b : Block n) :
    symbol a q k b = ∑ s, ((⟪(axis a b).val,k⟫ ^ orb b s : ℝ) : ℂ) • spinAtom a q b s := by
  rw [Fintype.sum_bool]
  rcases b with i|⟨i,l⟩
  · simp only [symbol,orb,spinAtom,axis,pow_zero,pow_one,Complex.ofReal_one,
      one_smul,smul_smul,diracSlash_add,mul_add,←add_assoc]
    rw [wilson_slash_anticommutator,real_inner_comm,Complex.ofReal_mul,Complex.ofReal_ofNat,
      mul_comm (2 : ℂ),add_comm]
  · simp [symbol,orb,spinAtom]

theorem transverse_curl (a : Axes n) (q : Wave n) (i : Fin n)
    (h : ⟪(a i).val,q i⟫ = 0) :
    (2 : ℂ) • spinAtom a q (.inl i) true =
      diracSlash (a i).val * diracSlash (q i) - diracSlash (q i) * diracSlash (a i).val := by
  have h0 := wilson_slash_anticommutator (a i).val (q i)
  simp only [h,mul_zero,Complex.ofReal_zero,zero_smul] at h0
  rw [spinAtom,two_smul,sub_eq_add_neg,neg_eq_of_add_eq_zero_left h0]

def spinProduct (a : Axes n) (q : Wave n) (v : Word j n) (z : Split j) :=
  (List.ofFn fun i => spinAtom a q (v i) (z i)).prod

def spinTrace (a : Axes n) (q : Wave n) (v : Word j n) (z : Split j) :=
  Diagonal.trace (spinProduct a q v z)

end UV.PairPlane.Rooted
