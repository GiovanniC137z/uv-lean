import UV.PauliFierzCoordinates

/-! Choose one photon, retaining all spectator coordinates. Summing over the selected slot gives the creation rule in the factorial normalization. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

abbrev Place := Mode × Config
variable {E:Type} [AddCommMonoid E]

def pick (F:Place→E) : Config→E
  | []=>0
  | k::x=>F (k,x)+pick (fun z=>F (z.1,k::z.2)) x

variable {Ω:Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableAdd₂ E]

theorem pick_tuple (n:ℕ) {F:Ω × Place→E} (m:Measurable F) :
    Measurable (fun p:Ω × (Fin n→Mode)=>pick (fun z=>F (p.1,z)) (List.ofFn p.2)) := by
  induction n generalizing Ω with
  | zero=>exact measurable_const
  | succ n ih=>
    let G (p:(Ω × Mode) × Place):=F (p.1.1,p.2.1,p.1.2::p.2.2)
    have a:Measurable G:=m.comp (measurable_fst.fst.prodMk
      (measurable_snd.fst.prodMk (cons_m measurable_fst.snd measurable_snd.snd)))
    have H:Measurable (fun t:Ω × (Fin (n+1)→Mode)=>t.2 0):=
      (measurable_pi_apply 0).comp measurable_snd
    have T:Measurable (fun t:Ω × (Fin (n+1)→Mode)=>fun i:Fin n=>t.2 i.succ):=
      measurable_pi_lambda _ fun i=>(measurable_pi_apply _).comp measurable_snd
    simp only [List.ofFn_succ,pick]
    exact (m.comp (measurable_fst.prodMk (H.prodMk ((tuple_m n).comp T)))).add
      ((ih a).comp ((measurable_fst.prodMk H).prodMk T))

theorem pick_joint {F:Ω × Place→E} (m:Measurable F) :
    Measurable (fun p:Ω × Config=>pick (fun z=>F (p.1,z)) p.2) :=
  on_config fun n=>pick_tuple n m

omit [MeasurableSpace Ω] in
theorem pick_m {F:Place→E} (m:Measurable F) : Measurable (pick F) :=
  (pick_joint (Ω:=Unit) (m.comp measurable_snd)).comp (measurable_const.prodMk measurable_id :
    Measurable (fun x:Config=>((),x)))

end UV.PauliFierz
