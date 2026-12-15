import BankInput
import GainChoice
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

variable {q : G → Int} {a z b v : Int} {t : Nat}

def labels (q : G → Int) (l : List (Nat → G)) :=
  l.map (fun f x => q (value f x))

theorem controls (e : Correct (alphabet N l) u E q b) : Limited N (labels q l) b := by
  obtain ⟨p,h,_,g,_⟩ := e
  refine ⟨p,?_⟩
  intro t ht
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
  exact ⟨by simp [baseValue,h],fun x hx => g _ (.inr ⟨_,hf,x,hx,.inl rfl⟩)⟩

theorem readPairs (p : Pick N (labels q l) z v)
    (mem : ∀ f∈l, ∀ x, x≤N → S (value f x))
    (sym : Centered S) (odd : ∀ g, S g → q (-g)= -q g) :
    ∃ x y m n, Send N l x m ∧ Send N l y n ∧ v=(m:Int)-n ∧ Track S q (x+ -y) z := by
  induction l generalizing z v with
  | nil =>
    cases p
    exact ⟨0,0,0,0,.nil,.nil,by omega,by rw [oppZero,zero_add];exact .nil⟩
  | cons f l ih =>
    cases p with
    | @cons _ _ z v i j hi hj h =>
      obtain ⟨x,y,m,n,w,t,e,r⟩ := ih h (fun f hf => mem _ (List.mem_cons_of_mem _ hf))
      have a := mem f (by simp) i hi
      have b' := mem f (by simp) j hj
      refine ⟨_,_,_,_,.cons hi w,.cons hj t,by omega,?_⟩
      have k := ((Track.one (q:=q) a).join ((Track.one b').opp sym odd)).join r
      rw [oppSum,shuffle]
      exact k

theorem fromBank {e : RegisterLower.Code G} {dec : G → Nat}
    (ok : Register.Works t N D e dec)
    (perm : (tables e t).Perm (l++r)) (ready : Ready N E l r) (he : 0<E) :
    Plan N l.length E ((2*D+N*r.length:Nat):Int) := by
  obtain ⟨_,q,b,u,co,small⟩ := ready
  obtain ⟨i,j,k,p,a,d,plan⟩ := pickPlan (controls co) he
  obtain ⟨x,y,m,n,hx,hy,z,tr⟩ := readPairs p
    (fun f hf x hx => Or.inr ⟨f,hf,x,hx,Or.inl rfl⟩) (letters N l) co.2.2.1
  have path := co.2.2.2.2 _ _ k tr (by omega) d
  obtain ⟨g,⟨v,hv⟩,⟨w,hw⟩⟩ := small _ path
  have left := hx.join hv
  have right := hy.join hw
  rw [←add_assoc y,add_comm x (-y),←add_assoc,opposite,zero_add] at right
  have h := collisionCost ok perm left right
  have := hw.countBound
  rw [show (labels q l).length=l.length by simp [labels]] at plan
  exact plan.raise (by omega)

theorem Plan.extra (p : Plan N n E v) (k : Nat) :
    Plan N (n+k) E (v+((N*k:Nat):Int)) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    obtain ⟨h,s,a,b,c,e,j,w⟩ := ih
    refine ⟨h,0::s,a,b,by rw [List.length_cons];omega,?_,by simpa using j,?_⟩
    · intro x hx;rcases List.mem_cons.mp hx with rfl|g
      · omega
      exact e _ g
    rw [costHead,constantCost b,Nat.mul_succ]
    omega

/-- From an arbitrary group encoder and a completely unrestricted decoder. -/
theorem registerLower {e : RegisterLower.Code G} {dec : G → Nat}
    (ok : Register.Works t N D e dec) (kill : Kills G E) (he : 0<E) :
    ∃ r : Nat, r*r≤1600*(Group.elems (G:=G)).length ∧
      Plan N t E ((2*D+2*(N*r):Nat):Int) := by
  obtain ⟨l,r,perm,ready⟩ := reserve N (tables e t) kill
  have plan := (fromBank ok perm ready he).extra r.length
  have h := perm.length_eq
  rw [tableCount,List.length_append] at h
  rw [←h] at plan
  exact ⟨r.length,ready.1,plan.raise (by omega)⟩

#print axioms registerLower
end RegisterLimit
