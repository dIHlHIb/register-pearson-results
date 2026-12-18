import CutDelta
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

theorem fourPlus (a b c d : Int) : a+b+(c+d)=a+c+(b+d) := by omega
theorem fourSub (a b c d : Int) : a+b-(c+d)=a-c+(b-d) := by omega

/-- Change the main coordinate by a unit and a half-turn. The origin
    is allowed to vary from row to row. -/
def Gauge (M r w : Int) (F : Row → Row) :=
  ∀ f, (F f).bit=f.bit ∧ ∀ i j, i≤255 → j≤255 →
    ((F f).m i-(F f).m j)%M=
    ((f.m i-f.m j)*r + if xor (f.bit i) (f.bit j) then w else 0)%M

theorem turn (e : M ∣ w+w) (b c : Bool) :
    ((if b then w else 0)+(if c then w else 0))%M=(if xor b c then w else 0)%M := by
  cases b <;> cases c <;> simp [Int.dvd_iff_emod_eq_zero.mp e]

theorem turnSub (e : M ∣ w+w) (b c : Bool) :
    ((if b then w else 0)-(if c then w else 0))%M=(if xor b c then w else 0)%M := by
  have h : (-w)%M=w%M := congrDiff.mpr (by rw [show -w-w= -(w+w) by omega];exact Int.dvd_neg.mpr e)
  cases b <;> cases c <;> simp [h]

theorem Gauge.back {F : Row → Row} (a : Gauge M r w F) (e : M ∣ w+w)
    (p : Delta (s.map F) x d b) :
    ∃ z, Delta s x z b ∧ d%M=(z*r+(if b then w else 0))%M := by
  induction s generalizing x d b with
  | nil =>
    obtain ⟨rfl,rfl,rfl⟩ := p.zero
    exact ⟨_,.nil,by simp⟩
  | cons f s ih =>
    rw [List.map_cons] at p
    obtain ⟨i,j,y,t,c,u,v,l,rfl,rfl,rfl⟩ := p.cons
    obtain ⟨z,m,g⟩ := ih l
    rw [(a f).1]
    refine ⟨_,(Delta.one f u v).add m,?_⟩
    rw [congrPlus ((a f).2 _ _ u v) g,Int.add_mul,
        fourPlus]
    exact congrPlus rfl (turn e _ _)

theorem Gauge.forward {F : Row → Row} (a : Gauge M r w F) (e : M ∣ w+w)
    (p : Delta s x d b) :
    ∃ z, Delta (s.map F) x z b ∧ z%M=(d*r+(if b then w else 0))%M := by
  induction s generalizing x d b with
  | nil =>
    obtain ⟨rfl,rfl,rfl⟩ := p.zero
    exact ⟨_,.nil,by simp⟩
  | cons f s ih =>
    obtain ⟨i,j,y,t,c,u,v,l,rfl,rfl,rfl⟩ := p.cons
    obtain ⟨z,m,g⟩ := ih l
    have q := (Delta.one (F f) u v).add m
    rw [(a f).1] at q
    refine ⟨_,q,?_⟩
    rw [congrPlus ((a f).2 _ _ u v) g,Int.add_mul,fourPlus]
    exact congrPlus rfl (turn e _ _)

def project (Q : Nat) (r w : Int) (f : Row) : Row := ⟨projected Q r w f,f.bit⟩

theorem projectGauge (e : 16*(Q:Int) ∣ w+w) :
    Gauge (16*(Q:Int)) r w (project Q r w) := by
  intro f
  refine ⟨rfl,?_⟩
  intro i j _ _
  simp only [project,projected]
  rw [Int.sub_emod,Int.emod_emod,Int.emod_emod,←Int.sub_emod,
    fourSub,←Int.sub_mul,show f.m i-f.m 0-(f.m j-f.m 0)=f.m i-f.m j by omega]
  apply congrPlus rfl
  rw [turnSub e]
  congr 2
  rw [xorSwap]
  simp

theorem Sharp.projected (h : Sharp (16*(Q:Int)) s) (e : 16*(Q:Int) ∣ w+w)
    (inv : ∃ a, (a*r)%(16*(Q:Int))=1) : Sharp (16*(Q:Int)) (s.map (project Q r w)) := by
  intro x d p k
  obtain ⟨z,q,u⟩ := (projectGauge e).back e p
  simp only [Bool.false_eq_true,if_false,Int.add_zero] at u
  obtain ⟨a,t⟩ := inv
  rw [List.length_map]
  apply h q
  apply Int.dvd_iff_emod_eq_zero.mpr
  have v := Int.dvd_iff_emod_eq_zero.mp k
  calc
    _ = (z*(a*r))%(16*(Q:Int)) := by rw [Int.mul_emod,t,Int.mul_one,Int.emod_emod]
    _ = 0 := by rw [Int.mul_left_comm,Int.mul_emod,←u,v,Int.mul_zero,Int.zero_emod]

#print axioms Sharp.projected
end RegisterLimit.Readout.Cut
