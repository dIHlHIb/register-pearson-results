import SlopeSelect
import SlopePair
import SlopeUpper

/-! The exact low-deficit law for arbitrary finite abelian sum registers.
    The decoders and position-specific message tables are unrestricted. -/
namespace Slope
open UniqueSum UniqueSum.Group
variable {G : Type} [Group G]

private theorem common {l : List (Row G)} (safe : Safe l) (size : 2 ≤ l.length)
    (tight : ∀ a ∈ l, Tight a)
    (pairs : ∀ a b rest, l.Perm (a::b::rest) → Pair a b) :
    ∃ d, ∀ a ∈ l, Tight a ∧ Straight a d := by
  classical
  match l with
  | [] => simp at size
  | [_] => simp at size
  | a::b::r =>
    have get (c : Row G) (hc : c ∈ b::r) : ∃ d, Straight a d ∧ Straight c d := by
      have p := (List.perm_cons_erase hc).cons a
      exact pairStraight (tight a (by simp)) (tight c (by simp [hc]))
        (safe_head (l:=[a,c]) (r:=(b::r).erase c) (safe_perm p safe))
        (pairs _ _ _ p)
    obtain ⟨d,sa,_⟩ := get b (by simp)
    refine ⟨d,fun c hc => ⟨tight c hc,?_⟩⟩
    rcases List.mem_cons.mp hc with rfl | hm
    · exact sa
    · obtain ⟨e,left,right⟩ := get c hm
      have de : d=e := cancelR _ _ _ (sa.2.2.symm.trans left.2.2)
      rwa [de]

private noncomputable def excess (a : Row G) := a.r + 3*q a - 52

private theorem sumExcess (l : List (Row G)) :
    52*l.length + total excess l = total RowN.r l + 3*total q l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change 52*(l.length+1)+(excess a+total excess l) =
      a.r+total RowN.r l + 3*(q a+total q l)
    have eq : excess a = a.r + 3*q a - 52 := rfl
    have := localPrice a
    omega

private theorem secondPrice : ∀ r : Fin 256, 43≤r.val+2*(255/(r.val+1)) := by
  set_option maxRecDepth 8192 in decide

private theorem exceptionalCost (l : List (Row G)) :
    25*l.length ≤ total RowN.r l + 2*total excess l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have ar : a.r ≤ 255 := by have := a.fit; have := a.len; omega
    have s : 43 ≤ a.r+2*(255/(a.r+1)) := secondPrice ⟨a.r,Nat.lt_succ_of_le ar⟩
    have := basicLevels a
    have eq : excess a = a.r+3*q a-52 := rfl
    change 25*(l.length+1) ≤ a.r+total RowN.r l + 2*(excess a+total excess l)
    omega

private theorem enoughSharp {bad good : List (Row G)} {k : Nat} {d : G}
    (t : 80*k ≤ (bad++good).length+7)
    (b : bad.length+2 ≤ 21*k)
    (r : total RowN.r (bad++good)+2 ≤ 28*(bad++good).length+24*k)
    (e : total excess (bad++good)+2 ≤ 21*k)
    (h : ∀ a ∈ good, Tight a ∧ Straight a d) : 8*k ≤ helpers d (bad++good) := by
  have lower := exceptionalCost bad
  have upper := priceHelpers d good h
  have add (f : Row G → Nat) :
      total f (bad++good) = total f bad+total f good := by simp [total,sumCat]
  rw [add] at r e
  rw [List.length_append] at t r
  unfold helpers at *
  rw [add]
  omega

private theorem minLevels {l : List (Row G)} (h : ∀ a ∈ l, Tight a) :
    7*l.length ≤ total q l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have tail := ih (fun x hx => h x (by simp [hx]))
    change 7*(l.length+1) ≤ q a + total q l
    rcases tightTypes (h a (by simp)) with h|h|h <;> omega

/-- Removing k states from the full 8t+1 register costs exactly 12k
    in worst-case absolute error, throughout the stated range. -/
theorem converse {t k D M : Nat} (size : 80*k ≤ t+7) (cap : M ≤ 8*t+1-k)
    (ok : Register.Feasible t 255 D M) : 14*t+12*k ≤ D := by
  apply Nat.le_of_not_gt
  intro cheap
  have nz := Register.nonempty ok
  obtain ⟨G,inst,rfl,l,len,safe,v,r⟩ := witness ok
  have volume := Nat.le_trans (baseGrow safe) (bound _)
  obtain ⟨good,bad,p,tight,pairs,charge⟩ := matching localPrice safe
  change bad.length+3*total q l ≤ total excess l+3*(inst.elems.length-1) at charge
  have slack := sumExcess l
  have be : bad.length+2 ≤ 21*k := by omega
  have low : total excess l+2 ≤ 21*k := by omega
  have count := p.length_eq
  rw [List.length_append] at count
  have sg := safe_head (safe_perm p safe)
  obtain ⟨d,straight⟩ := common sg (by omega) tight pairs
  have pm := p.trans List.perm_append_comm
  have big := minLevels tight
  obtain ⟨w,ww,less⟩ := denseLift (safe_perm pm safe)
    (fun a ha => (straight a ha).2) (by omega)
  rw [totalPerm RowN.r pm] at r
  rw [totalPerm excess pm] at low
  have cnt : (bad++good).length=t := pm.length_eq.symm.trans len
  have enough' := enoughSharp (by omega) be (by omega) low straight
  have done := manyLower ww (by omega : w+k ≤ 8*(bad++good).length)
    (valid_perm pm v) enough'
  omega

theorem exactRadius (t k : Nat) (size : 80*k ≤ t+7) :
    Register.Feasible t 255 (14*t+12*k) (8*t+1-k) ∧
    ∀ D M, M ≤ 8*t+1-k → Register.Feasible t 255 D M → 14*t+12*k ≤ D :=
  ⟨clippedMany t k (by omega),fun _ _ cap ok => converse size cap ok⟩

theorem exactStates (t k : Nat) (size : 80*(k+1) ≤ t+7) :
    Register.Optimal t 255 (14*t+12*k) (8*t+1-k) := by
  refine ⟨clippedMany t k (by omega),?_⟩
  intro M ok
  apply Nat.le_of_not_gt
  intro low
  have := converse (k:=k+1) size (by omega : M ≤ 8*t+1-(k+1)) ok
  omega

theorem eleven (D M : Nat) (cap : M ≤ 2048) (ok : Register.Feasible 256 255 D M) :
    3596 ≤ D := converse (k:=1) (by decide) cap ok

theorem elevenStates : Register.Optimal 256 255 3596 2048 :=
  exactStates 256 1 (by decide)

/-- Structural obstruction. Every fixed group meeting the inequality has
    an element whose first |G| multiples already cover all of G. -/
theorem cyclicNecessary {t D : Nat} {e : RegisterLower.Code G} {dec : G → Nat}
    (works : Register.Works t 255 D e dec)
    (size : 16 ≤ (Group.elems (G:=G)).length)
    (cost : 28*D + 43*(Group.elems (G:=G)).length ≤ 742*t + 43) :
    ∃ d : G, ∀ x : G, ∃ j, j < (Group.elems (G:=G)).length ∧ x = mul d j := by
  obtain ⟨l,len,safe,_,r⟩ := fixedWitness works
  obtain ⟨good,bad,p,tight,pairs,bill⟩ := matching localPrice safe
  change bad.length+3*total q l ≤ total excess l+3*((Group.elems (G:=G)).length-1) at bill
  have slack := sumExcess l
  have count := p.length_eq
  rw [List.length_append] at count
  have sg := safe_head (safe_perm p safe)
  obtain ⟨d,straight⟩ := common sg (by omega) tight pairs
  have span := (straightSpan (l:=good) (d:=d) (fun a ha => (straight a ha).2)).1
  have lower := minLevels tight
  exact ⟨d,spanCyclic sg span (by omega)⟩

theorem noncyclicEleven {D : Nat} {e : RegisterLower.Code G} {dec : G → Nat}
    (works : Register.Works 256 255 D e dec)
    (size : (Group.elems (G:=G)).length ≤ 2048)
    (noncyclic : ¬ ∃ d : G, ∀ x : G, ∃ j : Nat, x = mul d j) :
    3641 ≤ D := by
  apply Nat.le_of_not_gt
  intro cheap
  obtain ⟨l,len,safe,_,r⟩ := fixedWitness works
  have vol := Nat.le_trans (baseGrow safe) (bound _)
  have price := sumExcess l
  obtain ⟨d,gen⟩ := cyclicNecessary works (by omega) (by omega)
  exact noncyclic ⟨d,fun x => by obtain ⟨j,_,h⟩ := gen x; exact ⟨j,h⟩⟩

#print axioms cyclicNecessary
#print axioms noncyclicEleven
#print axioms converse
#print axioms exactRadius
#print axioms exactStates
#print axioms eleven
#print axioms elevenStates
end Slope
