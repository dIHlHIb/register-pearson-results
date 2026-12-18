import BinaryModel
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR)
variable {G : Type} [Group G] {S P : G → Prop} {g x y z : G} {a b n m i j : Nat}


def Sized (L : List Nat) (n : Nat) :=
  (∀ a∈L, 0<a ∧ a≤n) ∧ ∀ b t, L=b::t → ∀ a∈t, a≤b

theorem decompose (S : G → Prop) (n : Nat) (s : Sub S)
    (k : ∀ x, S x → mul x (2^n)=0) :
    ∃ L : List Nat, Sized L n ∧ Model S (layout L) := by
  obtain ⟨b,w,m⟩ := RegisterLower.least (fun j => ∀ x, S x → mul x (2^j)=0) n k
  have t := m n k
  cases b with
  | zero =>
    refine ⟨[],⟨by simp,by simp⟩,emptyModel s ?_⟩
    intro x v;have h := w x v
    rw [Nat.pow_zero,mul,mul,rightZero] at h;exact h
  | succ b =>
    have a : ∃ x, S x ∧ mul x (2^b)≠0 := by
      apply Classical.byContradiction;intro no
      have := m b (fun x v => Classical.byContradiction (fun p => no ⟨x,v,p⟩));omega
    obtain ⟨x,v,p⟩ := a
    have q := fullPeriod (w x v) p
    obtain ⟨r,h⟩ := projection s v q w
    have l : ¬ ker S r x := by
      intro z;have e : x=0 := h.fix.symm.trans z.2
      apply p;rw [e,timesZero]
    have fewer : card (ker S r)<card S := inc (fun _ e => e.1) l v
    obtain ⟨T,y,z⟩ := decompose (ker S r) (b+1) (Projects.kernel s h) (fun _ e => w _ e.1)
    refine ⟨(b+1)::T,⟨?_,?_⟩,prepend s h q z⟩
    · intro i j
      rcases List.mem_cons.mp j with rfl|j
      · omega
      have := y.1 i j;omega
    intro a l e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact fun i m => (y.1 i m).2
termination_by card S

variable {L : List Nat} {D : Device}

def All (G : Type) := fun _ : G => True
theorem Model.size (h : Model (All G) D) : D.group.elems.length=sizeOfGroup G := by
  letI := D.group
  obtain ⟨f,_,i,_,u⟩ := h
  have nd : (D.group.elems.map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (i _ _ e)) nodup)
  have cover (x : G) : x∈D.group.elems.map f := by
    obtain ⟨a,rfl⟩ := u x True.intro
    exact List.mem_map.mpr ⟨a,complete _,rfl⟩
  have p := (permFull nd cover).length_eq
  rwa [List.length_map] at p

theorem binaryLayout (h : sizeOfGroup G=2^n) :
    ∃ L, L.sum=n ∧ Sized L n ∧ Model (All G) (layout L) := by
  obtain ⟨L,c,d⟩ := decompose (All G) n ⟨True.intro,fun _ _ => True.intro⟩
    (fun x _ => by rw [←h];exact killSize G x)
  have e := d.size
  rw [layoutSize,h] at e
  exact ⟨L,Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq e))
    ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq e.symm)),c,d⟩


#print axioms binaryLayout
end RegisterLimit.Binary
