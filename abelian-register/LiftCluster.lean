import LiftMoves
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q : Nat} {p q : List Duo} {i j : Duo}

def Outlying (Q n : Nat) (b : Bool) (f : Row) :=
  ∃ d : Int, Offset [f] d b ∧ d%8=n ∧
    5≤d%(2*(Q:Int)) ∧ d%(2*(Q:Int))≤Q

/-- Differences against a fixed member are uniformly small. -/
theorem closeTo (h : Calibrated Q s) (p : Within [f,g] s)
    (u : Offset [f] a b) (v : Offset [g] d b) (l : a%8=d%8) :
    ∃ e : Int, d%(16*(Q:Int))=(a+e)%(16*(Q:Int)) ∧ 8 ∣ e ∧ -21≤e ∧ e≤21 := by
  have t : Offset [f,g] (-a+d) false := by simpa using u.rev.add v
  obtain ⟨e,x,y,z⟩ := t.short h p (by simp) (by omega)
  have m := congrDown x (show (8:Int) ∣ 16*(Q:Int) from ⟨2*Q,by omega⟩)
  simp only [List.length_cons,List.length_nil] at y z
  refine ⟨e,?_,by omega,by omega,by omega⟩
  have r := congrPlus (show a%(16*(Q:Int))=a%(16*(Q:Int)) from rfl) x
  rwa [show a+(-a+d)=d by omega] at r

/-- A cluster of the same flag and low three bits. The second conclusion
    tracks positivity once the anchor is known to be close to zero. -/
theorem cluster (h : Calibrated Q s) (p : Within (f::t) s)
    (u : Offset [f] a b) (na : a%8=n) (all : ∀ g∈t, Outlying Q n b g) :
    ∃ d e : Int, Offset t d (if t.length%2=0 then false else b) ∧
      d%(16*(Q:Int))=((t.length:Int)*a+e)%(16*(Q:Int)) ∧
      8 ∣ e ∧ -21*(t.length:Int)≤e ∧ e≤21*(t.length:Int) ∧
      (5≤a%(2*(Q:Int)) → a%(2*(Q:Int))≤24 →
        5*(t.length:Int)≤(t.length:Int)*(a%(2*(Q:Int)))+e ∧
        (n≠5 → 6*(t.length:Int)≤(t.length:Int)*(a%(2*(Q:Int)))+e)) := by
  induction t with
  | nil =>
    refine ⟨0,0,⟨_,_,_,_,_,_,.nil,.nil,rfl,rfl⟩,?_⟩;simp
  | cons g t ih =>
    obtain ⟨d,v,l,r,q⟩ := all g (by simp)
    obtain ⟨j,m,y,z,x⟩ := closeTo h (p.pair (List.mem_cons_self ..)) u v (na.trans l.symm)
    have m' : Within (f::t) s := ((Within.right [g] t).cons f).trans p
    obtain ⟨c,e,w,k,i,o,E,cost⟩ := ih m' (fun _ a => all _ (List.mem_cons_of_mem _ a))
    refine ⟨d+c,j+e,?_,?_,by omega,by rw [List.length_cons];omega,by rw [List.length_cons];omega,?_⟩
    · have z := v.add w
      rw [List.length_cons,show (if (t.length+1)%2=0 then false else b)=
        xor b (if t.length%2=0 then false else b) by
          split <;> split <;> first | omega | simp]
      exact z
    · rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,
        show (t.length:Int)*a+a+(j+e)=a+j+((t.length:Int)*a+e) by omega]
      exact congrPlus m k
    intro lo hi
    have z' := congrDown m (show 2*(Q:Int) ∣ 16*(Q:Int) from ⟨8,by omega⟩)
    have e' : d%(2*(Q:Int))=a%(2*(Q:Int))+j := by
      apply nearUnique (R:=2*(Q:Int))
      · rw [Int.emod_emod,z',Int.add_emod (a%_) j,Int.emod_emod,←Int.add_emod]
      · have := h.big;omega
      have := h.big;omega
    have c' := cost lo hi
    have t' : d%(2*(Q:Int))%8=d%8 := Int.emod_emod_of_dvd _ (downEight h)
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    constructor
    · omega
    intro ne
    have := c'.2 ne
    omega

#print axioms cluster
end RegisterLimit.Readout
