import BoostTally
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}
variable {q : G → Int} {a b Z U z : Int} {t c m d L K : Nat}
variable {J P V X : Nat}

abbrev sizeOfGroup (G : Type) [Group G] := (Group.elems (G:=G)).length

structure Frame (M E K L P J V X : Nat) : Prop where
  ep : 0<E
  kp : 0<K
  lp : 0<L
  pp : 0<P
  vp : 0<V
  xp : 0<X
  span : E≤L*K
  thin : M≤P*(K*K)
  long : P*K≤L
  hot : K*(K*K)*(2*J)≤2*L
  tail : X≤J
  count : J≤L
  tall : E≤J*V
  space : 2*X*V≤L
  square : M<P*P
  wide : 5*L≤E

def TightClip (N E L : Nat) (l : List (Nat → G)) (q : G → Int) (b U : Int) :=
  Limited N (labels q l) b ∧ 0≤direction N (labels q l) ∧
  U<(N:Int)*(labels q l).length-(N:Int)*(3*L:Nat) ∧
  Clip N (labels q l) b U E ∧ Strict (alphabet N l) q L

theorem tightClip (o : Safe N D (l++w++r)) (ok : BankOk N E l r q b)
    (hi : 0≤direction N (labels q l))
    (small : expense N D w.length r.length < (N:Int)*(labels q l).length-(N:Int)*(3*L:Nat)) :
    TightClip N E L l q b (expense N D w.length r.length) := by
  refine ⟨controls ok.choose_spec.1,hi,small,bankClip o ok,fromLoop o ok hi ?_⟩
  have := Int.mul_le_mul_of_nonneg_left (show (L:Int)≤((3*L:Nat):Int) by omega)
    (show 0≤(N:Int) by omega)
  omega

theorem anchor (e : Frame (sizeOfGroup G) E K L P J V X)
    (h : TightClip N E L l q b U) :
    ∃ g : G, 2*J<freq N l g ∧ Distinct g (P+1) := by
  obtain ⟨lim,hi,small,c,s⟩ := h
  have few := rare lim c small e.ep e.kp e.span (by omega)
  have many := manyPositive lim c small hi
  have thin := s.activeSize e.long e.pp e.thin
  have cap := Nat.le_trans (Nat.mul_le_mul_right (2*J) thin) e.hot
  obtain ⟨x,⟨a,p,w⟩,f⟩ := findActive (alphabet N l) q N K (2*J) l
    (fun y hy => Or.inr ⟨_,hy,_,Nat.le_refl _,Or.inl rfl⟩) (by omega)
  exact ⟨x,f,s.order a p (by omega : q x≤K) e.long⟩

theorem survives (e : Frame (sizeOfGroup G) E K L P J V X)
    (h : TightClip N E L l q b U) (hg : Distinct g (P+1)) (many : J<freq N l g) :
    alphabet N l g ∧ 0<(q g).natAbs ∧ (q g).natAbs≤V := by
  have u : alphabet N l g := by
    apply Classical.byContradiction
    intro no
    have v : ∃ f∈l, value f N=g := by
      apply Classical.byContradiction
      intro z
      have b : freq N l g=0 := by
        clear many h
        unfold freq
        suffices ∀ v : List (Nat → G), (¬∃ f∈v, value f N=g) →
            tally (fun f => value f N=g) v=0 from this l z
        intro v
        induction v with
        | nil => intro; rfl
        | cons f v ih =>
          intro y
          rw [tallyCons,if_neg (show ¬value f N=g from fun a => y ⟨f,by simp,a⟩)]
          exact ih (by rintro ⟨x,u,a⟩;exact y ⟨x,List.mem_cons_of_mem _ u,a⟩)
      omega
    obtain ⟨f,hf,v⟩ := v
    exact no (Or.inr ⟨f,hf,N,Nat.le_refl _,Or.inl v.symm⟩)
  obtain ⟨lim,hi,small,c,s⟩ := h
  refine ⟨u,?_,?_⟩
  · have few := rare lim c small e.ep e.kp e.span (by omega)
    have pos := manyPositive lim c small hi
    obtain ⟨x,⟨a,p,w⟩,_⟩ := findActive (alphabet N l) q N K 0 l
      (fun y hy => Or.inr ⟨_,hy,_,Nat.le_refl _,Or.inl rfl⟩) (by rw [Nat.mul_zero];omega)
    by_cases gz : q g=0
    · have t := packCount (fun _ : G => True) (fun i j => mul g i+mul x j)
        (n:=P) (List.range P) List.nodup_range (fun _ _ _ _ => trivial) (by
          intro i ii k kk j y jj yy eq
          have i' := List.mem_range.mp ii;have k' := List.mem_range.mp kk
          have t (i j : Nat) : Track (alphabet N l) q (mul g i+mul x j) (j*q x) := by
            have b := ((Track.one u).times s.1 s.2.1 i).join ((Track.one a).times s.1 s.2.1 j)
            rwa [shiftN,shiftN,gz,Int.mul_zero,Int.zero_add] at b
          have f (j : Nat) (z : j<P) : 0≤(j:Int)*q x ∧ (j:Int)*q x≤L := by
            have d := Int.mul_le_mul_of_nonneg_left (show q x≤(K:Int) by omega) (show 0≤(j:Int) by omega)
            have m := Nat.le_trans (Nat.mul_le_mul_right K (Nat.le_of_lt z)) e.long
            have b : (j:Int)*K≤L := by rw [←Int.natCast_mul];omega
            exact ⟨Int.mul_nonneg (by omega) (by omega),by omega⟩
          have m := t i j
          dsimp only at eq
          rw [eq] at m
          have := f j jj;have := f y yy
          have eq' := s.equal m (t k y) (by omega) (by omega)
          rw [Int.mul_comm,Int.mul_comm (y:Int)] at eq'
          have r := Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left (by omega) eq')
          subst y
          exact ⟨hg _ _ (by omega) (by omega) (cancelR _ _ _ eq),rfl⟩)
      rw [List.length_range] at t
      exact (Nat.not_lt_of_ge (Nat.le_trans t (bound _)) e.square).elim
    omega
  have z := rare lim c small e.ep e.vp e.tall (by have := e.count;omega)
  have v := rare (L:=3*L) lim.flip c.flip (by rw [show (flipRows (labels q l)).length=(labels q l).length by simp [flipRows]];exact small) e.ep e.vp e.tall
    (by have := e.count;omega)
  rw [heavyCount] at z
  rw [show flipRows (labels q l)=labels (fun x => -q x) l by simp [labels,flipRows,Function.comp_def],
    heavyCount] at v
  have key (f : G → Int) (h : tally (fun t => (V:Int)≤f (value t N)) l<J) : f g<V := by
    by_cases e : (V:Int)≤f g
    · have d := tallyCover (A:=fun t => value t N=g) (B:=fun t => (V:Int)≤f (value t N))
        (C:=fun _ => False) l (fun _ j => Or.inl (by dsimp only at j ⊢;rw [j];exact e))
      have z : tally (fun _ => False) l=0 := by simp [tally]
      unfold freq at many;omega
    omega
  have a := key q z;have b' := key (fun x => -q x) v
  dsimp only at b'
  omega
#print axioms anchor
#print axioms survives
end RegisterLimit
