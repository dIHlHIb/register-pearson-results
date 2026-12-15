import WeightLane
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

open RegisterLower (Fits extend extend_msg Code msg)
open Counting (count)
variable {t D L d N C P : Nat}


theorem octet (g : G) (F : V G) : dr (mul g 8) F=powD g 8 F := by
  have matchD (i : Nat) : powD g i F=traceX (List.replicate i g) F := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [powD,List.replicate_succ,traceX,ih]
      funext x;unfold dr plusV tr diff;rw [add_comm x]
  rw [matchD,show 8=2^(3:Nat) by decide,twiceTrace]
  funext x;unfold dr plusV tr diff;rw [add_comm x]

theorem Paid.sumShift {y : G}
    (p : Paid g h w L d (dr x F)) (q : Paid g h w L d (dr y F)) :
    Paid g h w L d (dr (x+y) F) := by
  have a := p.plus (q.move x)
  have e : tr x (tr y F)=tr (x+y) F := by funext z;simp only [tr,add_assoc]
  unfold dr at *
  rw [(trLin x).add,e,vassoc,←vassoc (tr x F),cancelV,nv] at a
  exact a

theorem Paid.mult (p : Paid g h w L d (dr x F)) (i : Nat) :
    Paid g h w L d (dr (mul x i) F) := by
  induction i with
  | zero =>
    have t : tr (0:G) F=F := by funext z;simp [tr,rightZero]
    rw [mul,dr,t,cancelV];exact Paid.zero
  | succ i ih => rw [mul];exact p.sumShift ih

def Hidden (g h : G) (w : Nat) (x : G) :=
  ∃ i, x=mul (mul g 8) i ∨ (5≤w ∧ x=mul (mul g 8) i+h)

def Level (w : Nat) := w=3 ∨ w=5 ∨ w=6 ∨ w=7
def quota (w : Nat) := if w=5 then 1 else if w=6 then 5 else 10
def need (r : Nat) := if r≤2 then 51+r else 61+r
def Allowed (g h : G) (w : Nat) (e : Nat → G) (r : Nat) := r=0 ∨
  (r≤quota w ∧ ∃ a b, a≤255 ∧ b+need r≤a ∧ Hidden g h w (delta (e a) (e b)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem choiceCost (kind : Level w) (r i : Nat) (q : r≤quota w)
    (fit : ¬max (i+1) (2*(i+1-w))*(91+r-10*i)≤255) :
    1≤r ∧ i+1≤8 ∧ (5≤w → i+1≤w) ∧ 91+r-10*i≤need r := by
  have bounds : r≤10 := by unfold quota at q;split at q;omega;split at q <;> omega

  have small : i<11 := by
    by_cases u : i<11
    · exact u
    rw [show 91+r-10*i=0 by omega,Nat.mul_zero] at fit;omega
  have one (k : Nat) (limit : k<11) :
      ∀ s w : Fin 11, Level w.val → s.val≤quota w.val →
      ¬max (k+1) (2*(k+1-w.val))*(91+s.val-10*k)≤255 →
      1≤s.val ∧ k+1≤8 ∧ (5≤w.val → k+1≤w.val) ∧ 91+s.val-10*k≤need s.val := by
    have all : ∀ l s w : Fin 11, Level w.val → s.val≤quota w.val →
        ¬max (l.val+1) (2*(l.val+1-w.val))*(91+s.val-10*l.val)≤255 →
        1≤s.val ∧ l.val+1≤8 ∧ (5≤w.val → l.val+1≤w.val) ∧ 91+s.val-10*l.val≤need s.val := by
      unfold Level quota need
      decide
    exact all ⟨k,limit⟩
  exact one i small ⟨r,by omega⟩ ⟨w,by unfold Level at kind;omega⟩ kind q fit

theorem bonusApprox (ax : Axes g h) (hh : h+h=0) (p : Paid g h w L d F)
    (kind : Level w) {e : Nat → G} (fail : Allowed g h w e r) (i : Nat) :
    ∃ A, Lives e 255 (91+r-10*i) F A ∧ Paid g h w L (d+(i+1)) (plusV F A) := by
  by_cases fit : max (i+1) (2*(i+1-w))*(91+r-10*i)≤255
  · exact approximate ax hh p e fit
  have q : r≤quota w := by rcases fail with a|⟨a,_⟩ <;> omega
  obtain ⟨pos,le,flag,gap⟩ := choiceCost kind r i q fit
  obtain ⟨_,a,c,u,v,k,t⟩ := fail.resolve_left (by omega)
  refine ⟨tr (delta (e a) (e c)) F,fun z r => ⟨a,c,u,by omega,r⟩,?_⟩
  change Paid _ _ _ _ _ (dr _ _)
  have m : Paid g h w L (d+(i+1)) (dr (mul g 8) F) := by
    rw [octet];exact (p.main 8).weaken (by omega)
  rcases t with eq|⟨k',eq⟩
  · rw [eq];exact m.mult k
  have := flag k'
  rw [eq];exact (m.mult k).sumShift ((p.flag hh).weaken (by omega))
#print axioms bonusApprox
end RegisterLimit.Weighted
