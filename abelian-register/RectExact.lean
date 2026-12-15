import RectLedger
namespace Slope.Rectangle
open UniqueSum UniqueSum.Group Reserve Grid
open RegisterLower (rightZero cancel)
variable {N s t D M : Nat} {G : Type} [Group G] {d : G}
    {a : RowN N G} {l c f h g b e : List (RowN N G)}


private theorem spare (rect : N+1=s*(s+1)) (large : 4≤s)
    (bd : ∀ a∈e, Bounded d a) (lo : ∀ a∈e, ¬Lower d s a) :
    N*e.length≤total RowN.r e+s*total (width d) e := by
  induction e with
  | nil => simp
  | cons a e ih =>
    have := ih (fun b m => bd b (by simp [m])) (fun b m => lo b (by simp [m]))
    have bill : N≤a.r+s*width d a := by
      have := lo a (by simp)
      unfold Lower at this
      by_cases eq : width d a=s
      · have := tariff rect large a.r _ (Nat.le_trans (basicLevels a) (bd a (by simp)).1)
        rw [Nat.mul_succ] at rect
        rw [eq]
        omega
      have := Nat.mul_le_mul_left s (show s+1≤width d a by omega)
      omega
    change N*(e.length+1)≤a.r+total RowN.r e+s*(width d a+total (width d) e)
    rw [Nat.mul_succ,Nat.mul_add]
    omega

theorem force (rect : N+1=s*(s+1)) (large : 4≤s) (inj : LongN N d)
    (bd : ∀ a∈l, Bounded d a) (ok : Valid l D) (root : bases l=0) (radius : total RowN.r l≤2*D)
    (top : 2*D<s*l.length) (slope : 2*D+s*total (width d) l<N*l.length)
    : False := by
  obtain ⟨low,b,p,lo,lg⟩ := cut (Lower d s) l
  obtain ⟨h,e,pb,hi,rest⟩ := cut (Upper d s) b
  have perm : l.Perm ((low++h)++e) := p.trans (by rw [List.append_assoc]; exact pb.append_left _)
  have bounded {r : List (RowN N G)} (pr : l.Perm r) (a) (m : a∈r) := bd a (pr.mem_iff.mpr m)
  have out (a) (m : a∈e) : ¬Lower d s a ∧ ¬Upper d s a :=
    ⟨lg a (pb.mem_iff.mpr (List.mem_append_right _ m)),rest a m⟩
  by_cases few : low.length≤h.length
  · obtain ⟨x,y,pth,cost,_⟩ := exchange rect large inj
      (fun a m => bounded perm a (List.mem_append_left _ m)) lo hi few
    obtain ⟨u,v,base,r⟩ := baseline e
    have t := pathAppend pth base
    rw [zero_add] at t
    have := valid_perm perm ok _ _ t
    have := spare rect large (d:=d) (e:=e)
      (fun a m => bounded perm a (List.mem_append_right _ m)) (fun a m => (out a m).1)
    rw [perm.length_eq,List.length_append,Nat.mul_add,totalPerm (width d) perm,addTotal,Nat.mul_add] at slope
    omega
  obtain ⟨c,f,pc,rich,poor⟩ := cut (Anchor d s) low
  have sz := pc.length_eq
  rw [List.length_append] at sz
  have skip (a) (m : a∈f++e) : Other d s a := by
    rcases List.mem_append.mp m with mf|me
    · have mm := pc.mem_iff.mpr (List.mem_append_right _ mf)
      have w : width d a<s := lo a mm
      exact ⟨bounded perm a (by simp [mm]),poor a mf,fun y => by have := y.2; omega⟩
    · have w : ¬width d a<s := (out a me).1
      exact ⟨bounded perm a (by simp [me]),fun y => by have := y.2; omega,rest a me⟩
  have main := perm.trans ((pc.append_right h).append_right e)
  by_cases enough : h.length≤c.length
  · have ord := main.trans (Grid.swap c f h e)
    have bnd := ledger rect large inj (bounded ord) rich hi enough skip (valid_perm ord ok)
    have next : l.Perm ((h++(f++e))++c) := by
      apply ord.trans
      rw [List.append_assoc c h]
      exact List.perm_append_comm
    rw [←totalPerm (width d) ord,totalPerm (width d) next,←ord.length_eq,next.length_eq] at bnd
    exact funded rect large inj (bounded next) rich hi skip (valid_perm next ok)
      (by rwa [←basesPerm next]) (by rwa [←totalPerm RowN.r next])
      (by rwa [←next.length_eq]) (by rwa [←next.length_eq,←totalPerm (width d) next]) bnd
  let u := c++f.take (h.length-c.length)
  let v := f.drop (h.length-c.length)
  have split : u++v=c++f := by unfold u v; rw [List.append_assoc,List.take_append_drop]
  have n : u.length=h.length := by simp [u,List.length_take]; omega
  have ord : l.Perm ((u++h)++(v++e)) := by
    rw [←split] at main
    exact main.trans (swap u v h e)
  have lowu (a) (m : a∈u) : Lower d s a := by
    apply lo a
    apply pc.mem_iff.mpr
    rw [←split]
    exact List.mem_append_left _ m
  have pass (a) (m : a∈v++e) : Other d s a := by
    apply skip a
    rcases List.mem_append.mp m with mv|me
    · exact List.mem_append_left _ (List.mem_of_mem_drop mv)
    exact List.mem_append_right _ me
  have z := pairCost rect large inj
    (fun a m => bounded ord a (List.mem_append_left _ m)) lowu hi n pass (valid_perm ord ok)
  rw [←ord.length_eq,←totalPerm (width d) ord,Nat.mul_assoc 2 s] at z
  have id := congrArg (fun a => a*l.length) rect
  change (N+1)*l.length=s*(s+1)*l.length at id
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_succ,Nat.add_mul,Nat.mul_assoc] at id
  have bill := Nat.mul_le_mul_left s (show 2*(s*l.length)≤2*D+total (width d) l by omega)
  rw [Nat.mul_left_comm s 2,Nat.mul_add] at bill
  have lt := Nat.mul_le_mul_left (s-1) (Nat.le_of_lt top)
  rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul] at lt
  have := Nat.mul_le_mul_right (s*l.length) (show 1≤s by omega)
  rw [Nat.one_mul] at this
  omega

theorem capacity (rect : N+1=s*(s+1)) (large : 4≤s) (many : 3*s+1≤t)
    (top : 2*D<s*t) (slope : 2*D+s*M<N*t+s) : 2*D+M+4≤2*s*t := by
  have id := congrArg (fun a => a*t) rect
  change (N+1)*t=s*(s+1)*t at id
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_succ,Nat.add_mul,Nat.mul_assoc] at id
  apply Classical.byContradiction
  intro bad
  have h := Nat.mul_le_mul_left s (show 2*s*t≤2*D+M+3 by omega)
  have j := Nat.mul_le_mul_left (s-1) (show 2*D+1≤s*t by omega)
  rw [Nat.mul_assoc 2 s,Nat.mul_left_comm s 2,Nat.mul_add,Nat.mul_add,Nat.mul_comm s 3] at h
  rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul,Nat.mul_succ] at j
  have := Nat.mul_le_mul_right (2*D+1) (show 1≤s by omega)
  rw [Nat.one_mul,Nat.mul_succ] at this
  have := Nat.mul_le_mul_right (s*t) (show 1≤s by omega)
  rw [Nat.one_mul] at this
  omega

theorem floorWidth {w : Nat} (rect : N+1=s*(s+1)) (large : 4≤s) (many : 3*s+1≤t)
    (big : s*t≤w+t) : 2*N≤w := by
  have h := Nat.mul_le_mul_left (s-1) many
  rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul,Nat.mul_succ,Nat.mul_left_comm s 3] at h
  have := Nat.mul_le_mul_right s large
  rw [Nat.mul_succ] at rect
  have := Nat.mul_le_mul_right (3*s+1) (show 1≤s by omega)
  rw [Nat.one_mul,Nat.mul_succ,Nat.mul_left_comm s 3] at this
  omega

theorem converse (rect : N+1=s*(s+1)) (large : 4≤s) (many : 3*s+1≤t)
    (works : Register.Feasible t N D M) :
    s*t≤2*D ∨ N*t+s≤2*D+s*M := by
  by_cases a : s*t≤2*D
  · exact .inl a
  by_cases b : N*t+s≤2*D+s*M
  · exact .inr b
  have cap := capacity rect large many (D:=D) (M:=M) (by omega) (by omega)
  rw [Nat.mul_assoc 2 s] at cap
  obtain ⟨G,g,rfl,enc,dec,ok⟩ := works
  obtain ⟨l,len,safe,valid,z,r⟩ := rootedWitness ok
  have h := bound (Reach l)
  obtain ⟨d,w,ws,span⟩ := rectify rect large safe (by rw [len,Nat.mul_assoc]; omega)
  have wcap := spanBudget safe span
  obtain ⟨lim,bd⟩ := widths ws
  have qcap : total q l≤total (width d) l := by
    suffices ∀ g : List (RowN N G), (∀ a∈g, Bounded d a) → total q g≤total (width d) g from this l bd
    intro g
    induction g with
    | nil => intro; exact Nat.le_refl _
    | cons a l ih => intro f; exact Nat.add_le_add (f a (by simp)).1 (ih (fun b m => f b (by simp [m])))
  have bulkBound := bulk rect large l
  rw [len,Nat.mul_assoc] at bulkBound
  have wide := floorWidth (w:=w) rect large many (by omega)
  have inj : LongN N d := fun i j ij hj => injSpan safe span i j ij (by omega)
  have := Nat.mul_le_mul_left s (show total (width d) l+1≤(Group.elems (G:=G)).length by omega)
  rw [Nat.mul_succ] at this
  exact (force rect large inj bd valid z r (by rw [len]; omega)
    (by rw [len]; omega)).elim

theorem frontier (rect : N+1=s*(s+1)) (large : 4≤s) (many : 3*s+1≤t)
    (lo : (s-1)*t+1≤M) (hi : M≤s*t+1) :
    Register.Feasible t N D M ↔ min (s*t) ((s-1)*t+s*(s*t+1-M))≤2*D := by
  have mid : (s-1)*t+t=s*t := by rw [←Nat.succ_mul, show (s-1).succ=s by omega]
  have rev : N+1=(s+1)*s := by rw [rect,Nat.mul_comm]
  constructor
  · intro f
    rcases converse rect large many f with a|b
    · omega
    have id := congrArg (fun a => a*t) rect
    change (N+1)*t=s*(s+1)*t at id
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_succ,Nat.add_mul,Nat.mul_assoc] at id
    have := congrArg (fun a => s*a) (show s*t+1-M+M=s*t+1 by omega)
    change s*(s*t+1-M+M)=s*(s*t+1) at this
    rw [Nat.mul_add,Nat.mul_succ] at this
    omega
  intro h
  apply IntervalRows.physical
  by_cases flat : s*t≤2*D
  · apply IntervalRows.upper (s:=s) (g:=s+1) (h:=s+1) (k:=t) (by omega) rev (by omega)
      (by omega) (by rw [rev]; exact Nat.mul_le_mul_left _ (by omega)) (by omega) (by omega)
    simpa using flat
  apply IntervalRows.upper (s:=s) (g:=s+1) (h:=s) (k:=s*t+1-M) (by omega) rev
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show s+1-s=1 by omega,Nat.mul_one]
  omega

#print axioms force
#print axioms converse
#print axioms frontier
end Slope.Rectangle
