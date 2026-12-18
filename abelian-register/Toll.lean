import Gap
import Exchange
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {U P N H : Int}

def Toll (Q : Nat) (f : Row) (U P N : Int) (b : Bool) (H : Int) :=
  ∀ i j, i≤255 → j≤255 → ∀ d : Int, -7≤d → U*d≤(8*(Q:Int)) →
    (f.m i-f.m j)%(16*(Q:Int))=(U*d)%(16*(Q:Int)) → xor (f.bit i) (f.bit j)=wire b d →
      (if 0≤d then P*d else N*d)≤(i:Int)-j+H

theorem paid (h : Sharp (16*(Q:Int)) ([f]++t++s)) (p : Stock Q t U P N b)
    (w : Offer s 0 false z) (k : 51*(s.length:Int)+49≤z+H) : Toll Q f U P N b H := by
  intro i j l r d u a e v
  have A := Delta.one f l r
  obtain ⟨y,B,L⟩ := p d u a
  obtain ⟨m,C,K⟩ := w
  have E := A.flip.add B
  rw [v,Bool.xor_self] at E
  have V := h (E.add C) (by
    rw [Int.add_zero,show -(f.m i-f.m j)+U*d=U*d-(f.m i-f.m j) by omega]
    exact congrDiff.mp e.symm)
  simp only [List.length_append,List.length_cons,List.length_nil] at V
  omega

theorem xorShift {e v y : Bool} (h : xor c e=xor v y) : xor c v=xor e y := by
  revert h;cases c <;> cases e <;> cases v <;> cases y <;> decide

def color (f : Row) (b : Bool) (i : Nat) := xor (f.bit i) (wire b (f.m i))

theorem colorWire {d : Int} (h : color f b i=color f b j)
    (v : (f.m i-f.m j)%(16*(Q:Int))=d%(16*(Q:Int))) : xor (f.bit i) (f.bit j)=wire b d := by
  have h' := xorShift h
  rw [h',←wireAdd]
  have A := congrDown v (show (2:Int) ∣ 16*(Q:Int) from ⟨8*Q,by omega⟩)
  unfold wire;rw [show (f.m i+f.m j)%2=d%2 by omega]

def hue (f : Row) (b : Bool) (i : Nat) :=
  2*(xor (f.bit i) (wire b (f.m i/2))).toNat+(f.m i%2).toNat

theorem hueWire {d : Int} (h : hue f b i=hue f b j)
    (v : (f.m i/2-f.m j/2)%(8*(Q:Int))=d%(8*(Q:Int))) :
    (f.m i-f.m j)%(16*(Q:Int))=(2*d)%(16*(Q:Int)) ∧ xor (f.bit i) (f.bit j)=wire b d := by
  unfold hue at h
  have E : xor (f.bit i) (wire b (f.m i/2))=xor (f.bit j) (wire b (f.m j/2)) := by
    apply (show ∀ a b : Bool, a.toNat=b.toNat → a=b by decide)
    omega
  refine ⟨?_,?_⟩
  · apply congrDiff.mpr
    obtain ⟨k,l⟩ := congrDiff.mp v
    refine ⟨k,?_⟩
    rw [show 16*(Q:Int)=2*(8*Q) by omega,Int.mul_assoc]
    omega
  rw [xorShift E,←wireAdd]
  have A := congrDown v (show (2:Int) ∣ 8*(Q:Int) from ⟨4*Q,by omega⟩)
  unfold wire;rw [show (f.m i/2+f.m j/2)%2=d%2 by omega]

theorem Few.trace (h : Few f n) (v : Traces f g) : Few g n := by
  obtain ⟨l,b,e⟩ := h
  exact ⟨l,b,fun i j u w q => v _ _ u w (e _ _ u w q).1 (e _ _ u w q).2⟩

#print axioms paid
end RegisterLimit.Readout.Cut
