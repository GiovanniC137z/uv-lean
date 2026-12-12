import UV.CTRootedRadialLine

/-! Count every incidence once across all charged components.
The two ends of a self-edge are distinct and can be on the same
component. A proof of proper incidence does not use momentum
nonvanishing, bounds, or any equality of analytic amplitudes. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

variable {E C : Type*}

inductive CTRootedMark (P E : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  | internal (endpoint : E × Bool) (coordinate : P)
  | transverse (z : ℂ) (k : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) (L : CTReadout P)
  | other (coordinate : P)

namespace CTRootedMark

def endLabel : CTRootedMark P E → Option (E × Bool)
  | .internal j _ => some j
  | _ => none

def external : CTRootedMark P E → ℝ
  | .transverse _ k _ _ => min 1 ‖k‖
  | _ => 1

def scale (F : E × Bool → ℝ) : CTRootedMark P E → ℝ
  | .internal j _ => F j
  | .transverse _ k _ _ => min 1 ‖k‖
  | .other _ => 1

def normalized (X : ThinCurrentPlane) : CTRootedMark P E → P
  | .internal _ v => v
  | .transverse z k e L => L.value (ctNormalizedMode z k k X e)
  | .other v => v

def physical (X : ThinCurrentPlane) (F : E × Bool → ℝ) : CTRootedMark P E → P
  | .internal j v => F j • v
  | .transverse z k e L => L.value (ctSelectedMode z k k X e)
  | .other v => v

theorem physical_eq (X : ThinCurrentPlane) (F : E × Bool → ℝ) (a : CTRootedMark P E) :
    a.physical X F = a.scale F • a.normalized X := by
  cases a with
  | internal => rfl
  | other => simp [physical,scale,normalized]
  | transverse z k e L =>
    rw [physical,ct_selected_mode_factor z k k X e (fun _ _ => rfl),L.scale]
    rfl

theorem scale_product (F : E × Bool → ℝ) (l : List (CTRootedMark P E)) :
    (l.map (scale F)).prod = (l.map external).prod * ((l.filterMap endLabel).map F).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases a <;> simp [ih,scale,external,endLabel] <;> ring

end CTRootedMark

section
variable [Fintype E] [Fintype C]

def ctAllEnds (marks : C → List (CTRootedMark P E)) : Prop :=
  (Finset.univ.toList.flatMap (fun i => (marks i).filterMap CTRootedMark.endLabel)).Perm
    (Finset.univ : Finset (E × Bool)).toList

theorem ct_mark_product (marks : C → List (CTRootedMark P E)) (hm : ctAllEnds marks)
    (F : E × Bool → ℝ) :
    (∏ i, ((marks i).map (CTRootedMark.scale F)).prod) =
      (∏ i, ((marks i).map CTRootedMark.external).prod) * ∏ j, F j := by
  let L := fun i => (marks i).filterMap CTRootedMark.endLabel
  have he (l : List C) :
      (l.map (fun i => ((L i).map F).prod)).prod = ((l.flatMap L).map F).prod := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.prod_cons,List.flatMap_cons,List.map_append,List.prod_append,ih]
  simp only [CTRootedMark.scale_product,Finset.prod_mul_distrib]
  apply congrArg (_ * ·)
  have h := (List.Perm.map F hm).prod_eq
  rw [← Finset.prod_map_toList,← Finset.prod_map_toList (Finset.univ : Finset (E × Bool))]
  exact (he _).trans h

end

theorem ct_jet_marks (f : P → ℂ) (X : ThinCurrentPlane) (F : E × Bool → ℝ)
    (us : List (CTRootedMark P E)) (x : P) :
    ctJet (us.map (CTRootedMark.physical X F)) f x =
      (us.map (CTRootedMark.scale F)).prod • ctJet (us.map (CTRootedMark.normalized X)) f x := by
  induction us generalizing x with
  | nil => simp [ctJet]
  | cons u us ih =>
    let c := u.scale F
    let g := fun t : ℝ => ctJet (us.map (CTRootedMark.normalized X)) f (x+t • u.normalized X)
    have hc : deriv (fun t : ℝ => ctJet (us.map (CTRootedMark.normalized X)) f
          (x+t • (c • u.normalized X))) 0 = c • deriv g 0 := by
      simpa only [g,zero_mul,smul_smul,mul_comm c] using deriv_comp_mul_left c g 0
    simp only [List.map_cons,List.prod_cons,ctJet,ih,← Pi.smul_def,deriv_const_smul']
    dsimp only [c] at hc
    rw [CTRootedMark.physical_eq,hc,smul_smul,mul_comm]

theorem CTRootedSource.bare_marks (U : CTRootedSource Q P K) (H : RootedHopping ι)
    {m : ℝ} (hm : 0 < m) (k : K) (X : ThinCurrentPlane) (s : Q) (x : RootMomentum)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (F : E × Bool → ℝ) (us : List (CTRootedMark P E)) :
    U.bareCoefficient H m (us.map (CTRootedMark.physical X F)) k X s x t =
      (us.map (CTRootedMark.scale F)).prod •
        U.bareCoefficient H m (us.map (CTRootedMark.normalized X)) k X s x t := by
  obtain ⟨S,hS,hT⟩ := ((U.prepared_coefficient H hm (us.map (CTRootedMark.physical X F)) k).and
    (U.prepared_coefficient H hm (us.map (CTRootedMark.normalized X)) k)).exists
  rw [← (hS.2 hS.1 X s x).1 t ht,← (hT.2 hS.1 X s x).1 t ht,finiteCoefficient,
    dif_pos hS.1,finiteCoefficient,dif_pos hS.1]
  exact ct_jet_marks _ _ _ _ _

end UV.SectorPlane
