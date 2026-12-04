import UV.HeatLinkSourceIncidence

/-! Actual Maxwell testers inside the Gaussian integral. A pair of charged
endpoints receives two harmonic factors. An endpoint paired to a fixed
boundary probe carries its one harmonic factor and a fixed covariance.
Two boundary probes contract at the boundary. -/
noncomputable section
open Classical MeasureTheory Finset Real UV.SectorPlane UV.MarkedRoot.OrderedAction
namespace UV.HeatLinkMarks.SourceIncidence

def height (r : ℝ) (active : Bool) (p : OSFourSpace) := if active then exp (-(r*‖p‖)) else 1
def covariance {b : NormalReciprocalBasis} (u v : UnitVector OSFourSpace) (p q : NormalReciprocalLattice b) :=
  if p= -q then wilsonTransverseEntry u v p/‖(p:OSFourSpace)‖^2 else 0

private theorem split_endpoints {n : ℕ} (a : Fin n→ℝ) (P : List (Fin n×Fin n))
    (hP : P∈UV.CurvatureWick.matchings n (List.ofFn (fun i : Fin n => i))) :
    (P.map (fun e => a e.1*a e.2)).prod=∏ i,a i := by
  have E := (UV.CurvatureWick.matching_endpoints_perm hP).map a |>.prod_eq
  have prod (l : List (Fin n×Fin n)) : ((UV.CurvatureWick.endpoints l).map a).prod=(l.map fun e => a e.1*a e.2).prod := by
    induction l with
    | nil => rfl
    | cons e l ih => simpa only [UV.CurvatureWick.endpoints,List.flatMap_cons,List.cons_append,List.nil_append,
        List.map_cons,List.prod_cons,mul_assoc] using congrArg (fun y => a e.1*(a e.2*y)) ih
  simpa only [prod,List.map_ofFn,List.prod_ofFn,Function.comp_apply] using E

theorem tested_wick {b : NormalReciprocalBasis} (S : ModeCut b) {n : ℕ} (q : Fin n→S.modes)
    (v : Fin n→UnitVector OSFourSpace) (active : Fin n→Bool) (r : ℝ) :
    let law := fourierLaw S.modes
    let h := fun i => height r (active i) (q i).val
    let A := fun ξ => ∏ i,(h i:ℂ)*S.field (q i) (v i) ξ
    let K := fun i j => h i*h j*covariance (v i) (v j) (q i).val (q j).val
    Integrable A law ∧ (∫ ξ,A ξ ∂law) =
      (((UV.CurvatureWick.matchings n (List.ofFn (fun i : Fin n => i))).map
        (fun P => (P.map (fun e => K e.1 e.2)).prod)).sum:ℝ) := by
  intro law h A K
  have H := fourier_word S q v
  let Ps := UV.CurvatureWick.matchings n (List.ofFn (fun i : Fin n => i))
  let base := fun i j => covariance (v i) (v j) (q i).val (q j).val
  let fields := fun ξ => ∏ i,S.field (q i) (v i) ξ
  have eq (ξ) : A ξ=((∏ i,h i : ℝ):ℂ)*fields ξ := by simp only [A,fields,prod_mul_distrib,Complex.ofReal_prod]
  rw [show A=(fun ξ => ((∏ i,h i : ℝ):ℂ)*fields ξ) from funext eq]
  refine ⟨H.1.const_mul _,?_⟩
  rw [integral_const_mul,H.2,←Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  change (∏ i,h i)*(Ps.map (fun P => (P.map (fun e => base e.1 e.2)).prod)).sum=_
  rw [←List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro P hP
  have pairProd (l : List (Fin n×Fin n)) : (l.map (fun e => K e.1 e.2)).prod=
      (l.map (fun e => h e.1*h e.2)).prod*(l.map (fun e => base e.1 e.2)).prod := by
    induction l with
    | nil => simp
    | cons e l ih => simp only [List.map_cons,List.prod_cons,ih,K,base]; ring
  exact (pairProd P |>.trans (by rw [split_endpoints h P hP])).symm

theorem pair_types {b : NormalReciprocalBasis} (r : ℝ) (u v : UnitVector OSFourSpace)
    (p : NormalReciprocalLattice b) :
    let K := fun a b => height r a p*height r b (-p)*covariance u v p (-p)
    K true true = wilsonTransverseEntry u v p*photon r p ∧
    K true false = exp (-(r*‖(p:OSFourSpace)‖))*covariance u v p (-p) ∧
    K false false = covariance u v p (-p) := by
  dsimp only
  refine ⟨?_,by simp [height],by simp [height]⟩
  simp only [height,if_true,norm_neg,covariance,neg_neg,photon]
  rw [←exp_add,show -(r*‖(p:OSFourSpace)‖)+ -(r*‖(p:OSFourSpace)‖)= -(2*r*‖(p:OSFourSpace)‖) by ring]
  ring

end UV.HeatLinkMarks.SourceIncidence
