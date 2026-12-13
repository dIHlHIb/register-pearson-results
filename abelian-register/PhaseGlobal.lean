import PhaseLocal
import PlateauExact

namespace Slope
open UniqueSum UniqueSum.Group RegisterLower
variable {t N c r D M A C E : Nat} {G : Type} [Group G] {d : G}

theorem phaseAll {good bad : List (RowN N G)}
    (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (all : ∀ a ∈ good, Full c r a d)
    (safe : Safe (good++bad)) (valid : Valid (good++bad) D)
    (root : bases (good++bad)=0) (two : 2≤good.length)
    (size : (Group.elems (G:=G)).length=M)
    (dense : M+2*bad.length≤2*(c*good.length) ∨
      (M≤2*(c*good.length) ∧ 4*bad.length≤M))
    (lower : 2*bad.length≤M)
    (cost : 2*D≤r*(good++bad).length) (gen : Generates d) :
    ∀ a ∈ bad, Phase N r d a.f := by
  classical
  intro a ha
  have p := List.perm_cons_erase ha
  let l := bad.erase a
  have len : bad.length=l.length+1 := p.length_eq
  have perm : (good++bad).Perm (good++(a::l)) := p.append_left good
  have ss := safe_head safe
  have span := coverFull all
  have large := Nat.mul_le_mul_left c two
  rw [Nat.mul_comm c 2] at large
  have inj (i j : Nat) (lt : i<j) (le : j≤2*c) : mul d i≠mul d j :=
    injSpan ss span i j lt (by omega)
  have ord : d+d≠0 := by
    have ne := inj 0 2 (by decide) (by omega)
    simpa only [mul,RegisterLower.rightZero,ne_eq] using Ne.symm ne
  have tight : TightPaths r (c*good.length) d (a::l) := by
    intro k u v top path
    have h := rawAppend (fullPathFromZero hc rect inj all k top) path
    rw [opposite] at h
    have bound := rawCost (valid_perm perm valid) (by rw [←basesPerm perm,root]) h
    rw [perm.length_eq,List.length_append,Nat.mul_add] at cost
    omega
  have wide : r+1≤N := by
    have := Nat.le_mul_of_pos_right (r+1) (show 0<c by omega)
    rw [Nat.mul_succ] at rect
    omega
  apply phaseHead wide (M:=M) _ (by omega) (by omega) tight ord
  rwa [←size]

theorem phaseRestricted {e : Code G} {dec : G → Nat}
    (works : Register.Works t N D e dec)
    (hc : 2≤c) (rect : (r+1)*(c+1)=N+1) (p : StrictPrice N c r A C E)
    (limit : Enough t c r D (Group.elems (G:=G)).length A C E)
    (cost : 2*D≤r*t) :
    r*t = 2*D ∧ ∃ d : G, Generates d ∧ ∀ i, i<t → Phase N r d (e i) := by
  obtain ⟨l,len,s,v,z,b,labels⟩ := labeledWitness works
  obtain ⟨g,h,perm,eq,pairs,bill⟩ := strictPeel rect p s
  have ct := perm.length_eq
  rw [List.length_append] at ct
  rw [len] at bill
  have ub := Nat.mul_le_mul_left A b
  have cap : E*h.length+(A*r+C*c)*t+C ≤ A*(2*D)+C*(Group.elems (G:=G)).length := by omega
  obtain ⟨two,vol⟩ := limit h.length (by omega) cap
  rw [show t-h.length=g.length by omega] at two vol
  have ss := safe_perm perm s
  have reg := allClean hc rect eq
  obtain ⟨d,straight⟩ := Dual.common (safe_head ss) two reg pairs
  have full (a : RowN N G) (ha : a∈g) : Full c r a d :=
    ⟨(eq a ha).1,(eq a ha).2,reg a ha,straight a ha⟩
  have root : bases (g++h)=0 := by rw [←basesPerm perm,z]
  obtain ⟨large,gen,forms⟩ := fullDominates hc rect full ss (valid_perm perm v) root two vol
  rw [←perm.length_eq,len] at large
  have best := ProductBound.rectangle t N D (r+1) c (by omega) (by omega) rect.symm
    (by rw [Nat.add_sub_cancel,Nat.mul_comm t r]; omega)
  have lb := best.2 _ ⟨G,inferInstance,rfl,e,dec,works⟩
  have amount := Nat.mul_le_mul_left t hc
  rw [Nat.mul_two] at amount
  have others := phaseAll hc rect full ss (valid_perm perm v) root two rfl vol
    (by omega) (by rwa [←perm.length_eq,len]) gen
  refine ⟨by omega,d,gen,?_⟩
  intro i hi
  have order := perm.map RowN.f
  rw [labels] at order
  have mem := order.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_reverse.mpr
    (List.mem_range.mpr hi),rfl⟩)
  obtain ⟨a,ha,eqf⟩ := List.mem_map.mp mem
  rw [←eqf]
  rcases List.mem_append.mp ha with hg|hh
  · exact ⟨0,Nat.zero_le _,by simpa using forms a hg⟩
  · exact others a hh

#print axioms phaseAll
#print axioms phaseRestricted
end Slope
