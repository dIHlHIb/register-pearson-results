import BoostScale
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}
variable {q : G → Int} {a b Z U z : Int} {t c m d L K : Nat}
variable {J P V X : Nat}
variable {B : Nat}

theorem hotPrice (e : Frame (sizeOfGroup G) E K L P J V X)
    (h : TightClip N E L l q b U)
    (active : 0<(q g).natAbs) (cap : (q g).natAbs≤V) (du : d≤2*X)
    (f : (m+m)*K≤d)
    (p : Movable N E (labels q l) b ((↑(d*(q g).natAbs:Nat)):Int) U) :
    frontier N l.length E+((N*m:Nat):Int)≤U := by
  have upper := Nat.le_trans (Nat.mul_le_mul du cap) e.space
  have lower := Nat.mul_le_mul_left d active
  rw [Nat.mul_one] at lower
  obtain ⟨lim,hi,small,c,_⟩ := h
  have bound := mustSpend lim c small hi
  have j := e.kp
  have w := e.wide
  have v := Nat.mul_le_mul_left (m+m) j
  rw [Nat.mul_one] at v
  have rate : (E:Int)≤(K:Int)*L := by
    rw [←Int.natCast_mul,Nat.mul_comm];exact Int.ofNat_le.mpr e.span
  have z : ((m:Int)+m)*(K:Int)≤((d*(q g).natAbs:Nat):Int) := by
    rw [←Int.natCast_add,←Int.natCast_mul];omega
  have s := Int.mul_le_mul_of_nonneg_left (show (L:Int)≤((3*L:Nat):Int) by omega)
    (show 0≤(N:Int) by omega)
  have t := boost p lim (L:=L) (by omega) (Int.ofNat_lt.mpr e.lp) (Or.inl rate)
    (by omega) (by omega) e.ep (by omega : 0≤(m:Int)) (by omega) z (by omega)
  rwa [show (labels q l).length=l.length by simp [labels],←Int.natCast_mul] at t

omit [Group G] in
theorem carryPrice (h : frontier N l.length E+((N*m:Nat):Int)≤expense N D w.length r.length)
    (len : t=l.length+w.length+r.length) (cost : 2*(w.length+r.length)≤m+2*B) :
    frontier N t E≤((2*D+N*(2*B):Nat):Int) := by
  have a := (frontierIff.mpr (Int.le_refl (frontier N l.length E))).extra (w.length+r.length)
  rw [←Nat.add_assoc,←len] at a
  have j := frontierIff.mp a
  have u := Nat.mul_le_mul_left N cost
  rw [Nat.mul_add N m,←Nat.mul_assoc,Nat.mul_comm N 2,Nat.mul_assoc,Nat.mul_add N w.length] at u
  unfold expense at h
  rw [Nat.mul_add] at j
  omega

theorem hotFinish {v : List (Nat → G)} (e : Frame (sizeOfGroup G) E K L P J V X)
    (room : Room (sizeOfGroup G) K B X) (kill : Kills G E) (o : Safe N D v)
    (small : 2*D+N*(5*L)<N*v.length) (ord : Distinct g (P+1)) (freqG : 2*J<freq N v g) :
    frontier N v.length E≤((2*D+N*(2*B):Nat):Int) := by
  obtain ⟨l,w,r,d,perm,ready,c,u,cost,finish⟩ := assemble room kill N v g
  obtain ⟨lim,f,rate,fc⟩ := room.small _ ready.1 d _ u cost finish
  have bound := e.tail
  have n := e.spaceX
  have a := tallyPerm perm (fun t => value t N=g)
  rw [tallyAppend,tallyAppend] at a
  have h := tallyBound w (fun t => value t N=g)
  have h' := tallyBound r (fun t => value t N=g)
  have j : J<freq N l g := by unfold freq at *;omega
  obtain ⟨q,b,ok,hi⟩ := openBank ready
  have s := o.perm perm
  have t := tightClip s ok hi (shortfall perm small (by omega) q)
  obtain ⟨m,p,k⟩ := survives e t ord j
  have val := hotPrice e t p k u rate (useShift s ok c m)
  have len := perm.length_eq
  rw [List.length_append,List.length_append] at len
  exact carryPrice val len fc
#print axioms hotFinish
theorem boundedCore {v : List (Nat → G)} (e : Frame (sizeOfGroup G) E K L P J V X)
    (room : Room (sizeOfGroup G) K B X) (kill : Kills G E) (o : Safe N D v)
    (large : 10*L≤E) (many : 10*L≤v.length) :
    frontier N v.length E≤((2*D+N*(2*B):Nat):Int) := by
  by_cases j : N*v.length≤2*D+N*(5*L)
  · have := priceEnough N _ E D L large many j
    omega
  obtain ⟨l,r,perm,ready⟩ := reserve N v kill
  obtain ⟨q,b,ok,hi⟩ := openBank ready
  have c := room.thin _ ready.1
  have d := Nat.mul_le_mul_right r.length (show 1≤100*K by have := e.kp;omega)
  rw [Nat.one_mul] at d
  have s : v.Perm (l++[]++r) := by simpa using perm
  have p := e.spaceX
  have a := shortfall s (by omega : 2*D+N*(5*L)<N*v.length) (by simp;omega) q
  obtain ⟨g,m,gp⟩ := anchor e (tightClip (o.perm s) ok hi a)
  apply hotFinish e room kill o (by omega) gp
  unfold freq at *
  rw [tallyPerm perm,tallyAppend]
  omega

theorem boundedRegister (e : Frame (sizeOfGroup G) E K L P J V X)
    (room : Room (sizeOfGroup G) K B X) (kill : Kills G E) (o : Achieves G t N D)
    (large : 10*L≤E) (many : 10*L≤t) :
    frontier N t E≤((2*D+N*(2*B):Nat):Int) := by
  obtain ⟨enc,dec,c⟩ := o
  have valid : Safe N D (tables enc t) :=
    fun y i j p r => collisionCost c (.refl _) p r
  have u := boundedCore e room kill valid large (by rw [tableCount];exact many)
  rwa [tableCount] at u

#print axioms boundedRegister
end RegisterLimit
