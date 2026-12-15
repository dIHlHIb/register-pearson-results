import WeightPanel
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

open RegisterLower (Fits extend extend_msg Code msg)
open Counting (count)
variable {S : G → Prop} {d L N C P t : Nat}

def clipped (N w i : Nat) := if i<2*w then N/(i+1) else 0

theorem clippedStep (N w i : Nat) : clipped N w (i+1)≤clipped N w i := by
  unfold clipped
  split
  · rename_i u
    rw [if_pos (by omega)];exact Nat.div_le_div_left (by omega) (by omega)
  exact Nat.zero_le _

theorem panelExtract (ax : Panel g S) (p : Budget g S w L d F)
    (one : F 0=true) (e : Nat → G) (N : Nat) :
    ∃ i A, Lives e N (clipped N w i) F A ∧ Budget g S w L (d+i) A ∧ A 0=true := by
  let R (i : Nat) := ∃ A, Lives e N (clipped N w i) F A ∧
    Budget g S w L (d+(i+1)) (plusV F A) ∧ A 0=true
  have app (i : Nat) : ∃ A, Lives e N (clipped N w i) F A ∧
      Budget g S w L (d+(i+1)) (plusV F A) := by
    unfold clipped
    split
    · exact panelApprox ax p e (by rw [Nat.mul_comm];exact Nat.div_mul_le_self _ _) (by omega)
    exact ⟨F,Lives.id,by rw [cancelV];exact Budget.zero⟩
  have endR : R (2*w) := by
    exact ⟨F,by rw [clipped,if_neg (by omega)];exact Lives.id,by rw [cancelV];exact Budget.zero,one⟩
  obtain ⟨i,⟨A,l,u,a⟩,best⟩ := RegisterLower.least R (2*w) endR
  cases i with
  | zero =>
    have t := (p.plus (u.weaken (show d≤d+(0+1) by omega)))
    rw [←vassoc,cancelV,nv] at t
    exact ⟨0,A,l,t,a⟩
  | succ i =>
    obtain ⟨B,r,q⟩ := app i
    have v := (u.weaken (show d+(i+1)≤d+(i+1+1) by omega)).plus q
    rw [vshuffle,cancelV,nv] at v
    have no : B 0=false := Bool.eq_false_iff.mpr (fun x => by
      have := best i ⟨B,r,q,x⟩;omega)
    exact ⟨i+1,plusV A B,l.plus (r.weaken (clippedStep _ _ _)),v,by simp [plusV,a,no]⟩

theorem panelSpend (ax : Panel g S)
    (price : ∀ i, C≤clipped N w i+P*i)
    (e : Code G) (t : Nat) (p : Budget g S w L d F) (one : F 0=true) :
    ∃ x y, Fits t N x ∧ Fits t N y ∧ F (delta (msg t e x) (msg t e y))=true ∧
      count t y+t*C+P*d≤count t x+P*L := by
  induction t generalizing d F with
  | zero =>
    refine ⟨fun _ => 0,fun _ => 0,fun _ _ => by omega,fun _ _ => by omega,?_,?_⟩
    · rwa [delta,opposite]
    simp only [count,Nat.zero_mul,Nat.zero_add]
    exact Nat.mul_le_mul_left P (p.stop one)
  | succ t ih =>
    obtain ⟨i,A,alive,q,a⟩ := panelExtract ax p one (e t) N
    obtain ⟨x,y,u,v,s,l⟩ := ih q a
    obtain ⟨c,b,fit,gap,eq⟩ := alive _ s
    refine ⟨extend t c x,extend t b y,extendFits u fit,extendFits v (by omega),?_,?_⟩
    · rwa [extend_msg,extend_msg,glue]
    rw [extendCount,extendCount,Nat.succ_mul]
    rw [Nat.mul_add] at l
    have := price i;omega

#print axioms panelExtract
#print axioms panelSpend

end RegisterLimit.Weighted
