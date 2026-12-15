import AlphabetUpper
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}


variable {X S pad : Nat}

def blockSeq (X P : Nat) (U : Int) := Carrier.series X P U (fun _ => 1)
def stream (S pad X P : Nat) (U : Int) := gapText S pad (blockSeq X P U)
def dot (W : Nat) (x y : Seq) := total W (fun k => x k*y k)
def tail (W l : Nat) : Seq := fun k => if W-l≤k then 1 else 0

theorem repeats (x : Seq) (per : ∀ j, x (j+P)=x j) (n i : Nat) :
    total (n*P) (shift x i)=(n:Int)*total P x := by
  have oneBlock (l) : total P (shift x l)=total P x := by
    induction l with
    | zero => rw [show shift x 0=x by funext k; simp [shift]]
    | succ l ih =>
      have v := splitSum 1 P (shift x l)
      rw [Nat.add_comm 1 P,total.eq_2 _ P,ih,total.eq_2 _ 0,total.eq_1,Int.zero_add] at v
      change total P x+x (l+P)=x (l+0)+total P (shift (shift x l) 1) at v
      rw [per,atShift,Nat.add_zero] at v; omega
  rw [groups]
  have h : total n (fun j => total P (fun k => shift x i (j*P+k)))=
      total n (fun _ => total P x) := by
    apply congrSum
    intro j _
    simp only [shift,←Nat.add_assoc]
    exact oneBlock (i+j*P)
  rw [h,Carrier.flat]

theorem periodic (X P : Nat) (U : Int) (j : Nat) :
    blockSeq X P U (j+P)=blockSeq X P U j := by simp [blockSeq,Carrier.series]

theorem blockMoment (xp : 0<X) (room : X≤P) (f : Int → Int) (z : f 0=0) :
    total P (fun j => f (blockSeq X P U j))=f U+((P-X:Nat):Int)*f 1 := by
  have e := splitSum X (P-X) (fun j => f (blockSeq X P U j))
  rw [Nat.add_sub_of_le room] at e
  have l : total X (fun j => f (blockSeq X P U j))=f U := by
    have b := splitSum 1 (X-1) (fun j => f (blockSeq X P U j))
    rw [Nat.add_sub_of_le xp] at b
    have v : total (X-1) (fun j => f (blockSeq X P U (1+j)))=0 := by
      apply emptySum
      intro j hj
      rw [blockSeq,Carrier.series,Nat.mod_eq_of_lt (by omega),
        if_neg (by omega),if_neg (by omega),z]
    rw [b,v,total,total,Int.add_zero,Int.zero_add]
    simp [blockSeq,Carrier.series]
  have r : total (P-X) (fun j => f (blockSeq X P U (X+j)))=
      total (P-X) (fun _ => f 1) := by
    apply congrSum
    intro j hj
    rw [blockSeq,Carrier.series,Nat.mod_eq_of_lt (by omega),if_neg (by omega),if_pos (by omega)]
  rw [e,l,r,Carrier.flat]


theorem spinMoment (xp : 0<X) (room : X≤P) (xe : X%2=0) (pe : P%2=0) :
    total P (fun j => blockSeq X P U j*signed j)=U := by
  let f := fun j => (if j<1 then U else 0)
  let h := fun j => if j<X then signed j else 0
  have eq : total P (fun j => blockSeq X P U j*signed j)=
      total P (fun j => f j+(signed j-h j)) := by
    apply congrSum
    intro j hj
    rw [blockSeq,Carrier.series,Nat.mod_eq_of_lt hj]
    by_cases z : j=0
    · simp [f,h,z,xp,signed]
    simp only [f,h,if_neg z,if_neg (show ¬ j<1 by omega)]
    split <;> split <;> first | omega | simp
  have a : total P f=U := by
    unfold f
    rw [Carrier.first (by omega : 1≤P) (fun _ => U),Carrier.flat]
    simp
  unfold h at eq
  rw [eq,Carrier.add,Carrier.sub,a,Carrier.first room,Carrier.alternating,
    Carrier.alternating,xe,pe]; simp

theorem moment (start : i≤S) (fit : S≤T*P) (xp : 0<X) (room : X≤P)
    (f : Int → Int) (z : f 0=0) :
    total (T*P+pad) (fun k => f (stream S pad X P U (i+k)))=
      (T:Int)*(f U+((P-X:Nat):Int)*f 1) := by
  rw [stream,erase start fit pad f z,←blockMoment xp room f z]
  exact repeats (fun j => f (blockSeq X P U j)) (P:=P) (by intro j; dsimp only; rw [periodic]) _ _

theorem behind (e : W=b+n) (x y : Seq) (f : Seq)
    (blank : ∀ i, i<b → y i=0) (live : ∀ i, i<n → y (b+i)=f i) :
    dot W x y=dot n (shift x b) f := by
  rw [dot,dot,e,splitSum]
  have l : total b (fun j => x j*y j)=0 := by
    apply emptySum
    intro i hi; rw [blank i hi,Int.mul_zero]
  rw [l,Int.zero_add]
  apply congrSum
  intro i hi
  rw [live i hi]; rfl

theorem post (h : S+pad≤b) (i : Nat) :
    shift (shift (stream S pad X P U) i) b=shift (blockSeq X P U) (i+b+1-pad) := by
  funext j
  simp only [shift,stream,gapText]
  rw [if_neg (by omega),if_neg (by omega),show i+(b+j)+1-pad=i+b+1-pad+j by omega]

theorem tailDot (e : W=b+L*P) (h : S+pad≤b) (xp : 0<X) (room : X≤P) (i : Nat) :
    dot W (shift (stream S pad X P U) i) (tail W (L*P))=
      (L:Int)*(U+((P-X:Nat):Int)) := by
  rw [behind e _ _ (fun _ => 1) (by intro k hk; simp [tail,show ¬ W-L*P≤k by omega])
    (by intro k hk; simp [tail,show W-L*P≤b+k by omega]),post h,dot]
  simp only [Int.mul_one]
  rw [repeats _ (periodic X P U)]
  have l := blockMoment (U:=U) xp room id rfl
  simp only [id,Int.mul_one] at l
  rw [l]


open Pulses

theorem spinDot (e : W=b+q*P) (h : S+pad≤b) (xp : 0<X) (room : X≤P)
    (xe : X%2=0) (pe : P%2=0) (align : (b-pad)%2=0) (i : Nat) :
    dot W (shift (stream S pad X P U) i) (wave W (q*P))=
      (q:Int)*U*signed i := by
  let f := fun j => signed (q*P-1-j)
  have even : (q*P)%2=0 := by rw [Nat.mul_mod,pe]; simp
  have live (j) (hj : j<q*P) : wave W (q*P) (b+j)=f j := by
    unfold f signed wave
    rw [if_pos (by omega),show W-1-(b+j)=q*P-1-j by omega]
  rw [behind e _ _ f (by intro j hj; rw [wave,if_neg (by omega)]) live,post h,dot]
  let z := fun j => blockSeq X P U j*signed j
  have l (j) : z (j+P)=z j := by
    simp only [z,periodic,signed,show (j+P)%2=j%2 by omega]
  have a := repeats z l q (i+b+1-pad)
  rw [show total P z=U by exact spinMoment xp room xe pe] at a
  rw [←a,←factor]
  apply congrSum
  intro j hj
  simp only [f,z,shift,signed]
  (repeat' split) <;> first | omega | simp

theorem letters (S pad X P : Nat) (U : Int) (i : Nat) :
    stream S pad X P U i=0 ∨ stream S pad X P U i=1 ∨ stream S pad X P U i=U := by
  simp only [stream,gapText,blockSeq,Carrier.series,Int.mul_one]
  (repeat' split) <;> simp

#print axioms moment
#print axioms tailDot
#print axioms spinDot
#print axioms letters

end BinaryPearson
