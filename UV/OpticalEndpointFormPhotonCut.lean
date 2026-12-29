import UV.OpticalEndpointFormConserved

/-! Passing a matter-sector projection through the complete Hermite readout and the two CAR annihilators. Photon numbers are unrestricted in the resulting pair sector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}

open scoped Classical
abbrev sampleMatter (t:Waves):Occupied n→ₗ[ℂ] Matter (Signed n):=
  Band.read (Oscillator.basis MaxwellMode) t

theorem sample_cut (P:Finset (Signed n)→Prop) (x:Occupied n) (t:Waves) (S:Finset (Signed n)):
    sampleMatter t (cut (sector P) x) (S,())=if P S then sampleMatter t x (S,()) else 0:=by
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add x y a b=>
    simp only [map_add,←basis_pair (S,()),inner_add_right] at *
    rw [a,b];split <;>simp
  | single k z=>
    have c:cut (sector P) (Finsupp.single k z)=
        if P k.1 then Finsupp.single k z else 0:=by
      ext i
      by_cases m:i=k
      · subst i;rw [cut_at];split <;>simp_all [sector]
      simp [cut_at,Finsupp.single_eq_of_ne m];split <;>simp [Finsupp.single_eq_of_ne m]
    rw [c]
    by_cases p:S=k.1
    · rw [p];split <;>simp
    have w:sampleMatter t (Finsupp.single k z) (S,())=0:=by
      rw [←basis_pair,sampleMatter,sample_single,inner_smul_right,inner_smul_right,basis_delta,
        if_neg (by simp [p]),mul_zero,mul_zero]
    split <;>simp [w]

def Adjacent (P Q:Finset (Signed n)→Prop):Prop:=
  ∀ i k:Mode n,∀ S:Finset (Signed n), species true k∉S→species false i∉insert (species true k) S→
    (P (insert (species false i) (insert (species true k) S))↔Q S)

theorem net_adjacent:Adjacent (neutral (n:=n)) neutral:=by
  intro i k S a b
  rw [neutral,neutral,(add_pair i k S a b).1]
theorem pair_adjacent:Adjacent (doublet (n:=n)) (·=∅):=by
  intro i k S a b
  rw [doublet,neutral,(add_pair i k S a b).1,(add_pair i k S a b).2]
  by_cases p:S=∅
  · simp [p,net]
  simp [p]

end Lowest

end UV.WilsonForm
