import ResidueFee
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

open RegisterLower (Fits extend extend_msg Code msg)
open Counting (count)
variable {t D L d N C P : Nat}


theorem spendMarked (ax : Axes g h) (hh : h+h=0)
    (kind : Level w)
    (e : Code G) (t : Nat) (p : Paid g h w L d F) (one : F 0=true) :
    ∃ x y, Fits t 255 x ∧ Fits t 255 y ∧ F (delta (msg t e x) (msg t e y))=true ∧
      count t y+t*91+misses g h w e t+10*d≤count t x+10*L := by
  induction t generalizing d F with
  | zero =>
    refine ⟨fun _ => 0,fun _ => 0,fun _ _ => by omega,fun _ _ => by omega,?_,?_⟩
    · rwa [delta,opposite]
    simp only [count,misses,Nat.zero_mul,Nat.zero_add]
    exact Nat.mul_le_mul_left 10 (p.stop one)
  | succ t ih =>
    obtain ⟨i,A,alive,q,a⟩ := priceRow ax hh p one kind (e t)
    obtain ⟨x,y,u,v,s,l⟩ := ih q a
    obtain ⟨c,b,fit,gap,eq⟩ := alive _ s
    refine ⟨extend t c x,extend t b y,extendFits u fit,extendFits v (by omega),?_,?_⟩
    · rwa [extend_msg,extend_msg,glue]
    rw [extendCount,extendCount,Nat.succ_mul,misses]
    rw [Nat.mul_add] at l
    omega


theorem markedLower (ax : Axes g h) (hh : h+h=0) (killG : mul g (2^10)=0)
    (kind : Level w) {e : Code G} {dec : G → Nat} (ok : Register.Works t 255 D e dec) :
    t*91+misses g h w e t≤2*D+10*(2^10-1+w) := by
  classical
  have result := ok
  let A (x : G) := decide (x=0)
  have pos : 0<2^10 := by exact Nat.pow_pos (by decide)
  have init : Paid g h w (2^10-1+w) 0 A :=
    ⟨fun _ u => kill (annihilate killG _) (by omega),
     fun _ u => kill (annihilate killG _) (by omega)⟩
  obtain ⟨x,y,u,v,s,l⟩ := spendMarked ax hh kind e t init (by simp [A])
  have j : delta (msg t e x) (msg t e y)=0 := of_decide_eq_true s
  rw [delta_eq,zero_add] at j
  have := Register.collision result x y u v j
  rw [Nat.mul_zero] at l
  omega

theorem rigidity (ax : Axes g h) (hh : h+h=0) (killG : mul g 1024=0)
    {e : Code G} {dec : G → Nat} (ok : Register.Works 256 255 D e dec) (win : D≤6526) :
    misses g h 3 e 256≤16 ∧ misses g h 5 e 256≤36 := by
  have a := markedLower ax hh killG (w:=3) (.inl rfl) ok
  have b := markedLower ax hh killG (w:=5) (.inr (.inl rfl)) ok
  omega
#print axioms markedLower
#print axioms rigidity
end RegisterLimit.Weighted
