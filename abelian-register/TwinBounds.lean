import TwinRate
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}
variable {q : G → Int} {a b Z U z : Int} {t c m d L K : Nat}
variable {J P V X : Nat}
variable {B : Nat}
variable {p v : List (Nat → G)} {C M : Nat}

theorem twinBudget (kp : 0<K) (le : sizeOfGroup G≤K*L) (big : Deep N (100*K) w)
    (fit : 2*(r.length*(100*K))≤card (bank N w)) :
    w.length+r.length≤L ∧ 10*((4*(w.length+r.length)+1)*K)≤card (bank N w) := by
  obtain ⟨h,j⟩ := big
  have u := Nat.mul_le_mul_left (100*K) (show 1≤100*K by omega)
  rw [Nat.mul_one] at u
  have b := bound (bank N w)
  change card (bank N w)≤sizeOfGroup G at b
  rw [←Nat.mul_assoc,Nat.mul_comm w.length 100,Nat.mul_assoc] at j
  rw [←Nat.mul_assoc r.length,Nat.mul_comm r.length 100,Nat.mul_assoc 100] at fit
  constructor
  · apply Nat.le_of_mul_le_mul_right _ kp
    rw [Nat.add_mul,Nat.mul_comm L];omega
  rw [Nat.succ_mul (4*(w.length+r.length)),Nat.mul_assoc,Nat.add_mul];omega

theorem twinPrice (lp : 0<L) (ep : 10*L≤E)
    (o : Safe N D (l++w++r)) (ok : BankOk N E l r q b) (hi : 0≤direction N (labels q l))
    (small : expense N D w.length r.length < (N:Int)*(labels q l).length-(N:Int)*(3*L:Nat))
    (le : sizeOfGroup G≤K*L) (en : 10*((4*(w.length+r.length)+1)*K)≤card (bank N w)) :
    frontier N l.length E+((N*(2*(w.length+r.length)):Nat):Int)≤expense N D w.length r.length := by
  have lim := controls ok.choose_spec.1
  obtain ⟨W,Y,wp,_,up,ye,yh,side,g,mem,h,cap⟩ := adaptiveRate lim hi small (bankClip o ok) lp ep
  have mp := Nat.lt_of_lt_of_le (bankPositive N w) (bound _)
  obtain ⟨I,X,ip,many,low,top⟩ := adaptivePacking h cap le up en mp
  obtain ⟨d,j,v,c⟩ := packShift ip many g
  have shift := useShift o ok c mem
  have z := Nat.mul_le_mul_right (q g).natAbs j
  have x := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right (q g).natAbs v)
  have a := Nat.mul_le_mul_left (4*(w.length+r.length)) wp
  rw [Nat.mul_one] at a
  have rate : (E:Int)≤(W:Int)*L ∨ direction N (labels q l)≤(W:Int)*L := by
    rw [←Int.natCast_mul,Nat.mul_comm];omega
  let F := 2*(w.length+r.length)
  have zf : ((F:Int)+F)*(W:Int)≤((d*(q g).natAbs:Nat):Int) := by
    rw [←Int.natCast_add,←Int.natCast_mul,show F+F=4*(w.length+r.length) by unfold F;omega]
    omega
  have s := Int.mul_le_mul_of_nonneg_left (show (L:Int)≤((3*L:Nat):Int) by omega)
    (show 0≤(N:Int) by omega)
  have t := boost shift lim (L:=L) (by omega) (Int.ofNat_lt.mpr lp) rate
    (by omega) (by omega) (by omega) (by omega : 0≤(F:Int)) (by unfold F;omega) zf (by omega)
  rwa [show (labels q l).length=l.length by simp [labels],←Int.natCast_mul] at t
#print axioms twinPrice

theorem deepExact (kp : 0<K) (lp : 0<L) (ep : 10*L≤E) (tl : 10*L≤v.length)
    (le : sizeOfGroup G≤K*L) (kill : Kills G E) (o : Safe N D v)
    (perm : v.Perm (l++w)) (big : Deep N (100*K) w) :
    frontier N v.length E≤((2*D:Nat):Int) := by
  by_cases j : N*v.length≤2*D+N*(5*L)
  · exact priceEnough _ _ _ _ _ ep tl j
  obtain ⟨a,u,s,f,edge⟩ := deepBank perm big
  obtain ⟨l',r,h,ready,fit⟩ := secondBank (by omega) f edge kill
  have o' := s.trans (h.append_right u)
  rw [List.append_assoc] at o'
  have g := o'.trans ((List.perm_append_comm (l₁:=r) (l₂:=u)).append_left l')
  rw [←List.append_assoc] at g
  obtain ⟨thin,en⟩ := twinBudget kp le f fit
  obtain ⟨q,b,ok,hi⟩ := openBank ready
  have small := shortfall g (by omega : 2*D+N*(5*L)<N*v.length) thin q
  have val := twinPrice lp ep (o.perm g) ok hi small le en
  have len := g.length_eq
  rw [List.length_append,List.length_append] at len
  simpa using carryPrice (B:=0) val len (by omega)
#print axioms deepExact
end RegisterLimit
