import GridLift
import IntervalReverse

namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {N : Nat} {G : Type} [Group G] {d : G} {a : RowN N G} {l b g : List (RowN N G)}

def Fits (d : G) (a : RowN N G) (n : Nat) :=
  ∀ x, B a x → ∃ i, i≤n ∧ x=mul d i

noncomputable def width (d : G) (a : RowN N G) : Nat := by
  classical
  exact if h : ∃ n, Fits d a n then
    Classical.choose (RegisterLower.least (Fits d a) h.choose h.choose_spec)
    else 0

def Bounded (d : G) (a : RowN N G) :=
  q a≤width d a ∧ Fits d a (width d a)

theorem widths {w : Nat} (ws : Widths d l w) :
    total (width d) l≤w ∧ ∀ a∈l, Bounded d a := by
  induction ws with
  | nil => simp [total]
  | @cons a l n w lo cap _ ih =>
    have hn : ∃ n, Fits d a n := ⟨n,cap⟩
    have h : Fits d a (width d a) ∧ width d a≤n := by
      rw [width,dif_pos hn]
      have z := Classical.choose_spec (RegisterLower.least (Fits d a) hn.choose hn.choose_spec)
      exact ⟨z.1,z.2 n cap⟩
    have low : q a≤width d a := by
      have sub : ∀ x, B a x → x∈(List.range (width d a+1)).map (mul d) := by
        intro x hx
        obtain ⟨i,hi,eq⟩ := h.1 x hx
        exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),eq.symm⟩
      have := shortCover _ _ sub
      rw [List.length_map,List.length_range,cardB] at this
      omega
    exact ⟨Nat.add_le_add h.2 ih.1,by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|mem
      · exact ⟨low,h.1⟩
      exact ih.2 u mem⟩

def LongN (N : Nat) (d : G) := ∀ i j, i<j → j≤2*N → mul d i≠mul d j
abbrev Long (d : G) := LongN 255 d
def Exact (d : G) (a : RowN N G) := width d a=N/(a.r+1) ∧ 2≤width d a

theorem decoded (inj : LongN N d) (bd : Bounded d a) (ex : Exact d a) :
    width d a=q a ∧ Regular a ∧ Straight a d ∧
    ∃ f, IntervalRows.Filled N f ∧ f N=q a ∧
      ∀ x, x≤N → a.f x=mul d (f x)+a.f 0 := by
  have nb := basicLevels a
  have qe : width d a=q a := by have := bd.1; unfold Exact at ex; omega
  have large : 2≤q a := by rw [←qe]; exact ex.2
  have top : q a≤N := by rw [←qe,ex.1]; exact Nat.div_le_self _ _
  have sat := qe.symm.trans ex.1
  have reg : Regular a := ⟨peakAll large sat,sat,large⟩
  have cap : Fits d a (q a) := qe ▸ bd.2
  have ok : Compatible a a := by
    intro x y hx hy eq
    obtain ⟨i,hi,rfl⟩ := cap _ hx
    obtain ⟨j,hj,rfl⟩ := cap _ hy
    rw [←mul_add] at eq
    by_cases z : i+j=0
    · rw [show i=0 by omega,show j=0 by omega]; exact ⟨rfl,rfl⟩
    exact False.elim (inj 0 (i+j) (by omega) (by omega) eq.symm)
  have pa (i) (hi : i≤q a) : sample a i=mul d i := by
    apply (delta_eq _ _ _).mpr
    have v := coveredChain (a:=a) (r:=a.r) rfl reg.1 cap
      (fun u v lt le => inj _ _ lt (by omega)) (fun j => j*(a.r+1))
      (fun _ hj => sampleFit reg hj) (fun u v lt _ => by
        have := Nat.mul_le_mul_right (a.r+1) lt
        rw [Nat.succ_mul] at this
        dsimp
        omega) i hi
    simpa using v
  have straight := straighten reg reg ok pa pa
  refine ⟨qe,reg,straight,?_⟩
  have get (x : Nat) : ∃ i, x≤N → i≤q a ∧ a.f x=mul d i+a.f 0 := by
    by_cases fit : x≤N
    · by_cases small : x<a.r+1
      · rcases twoLevels reg reg ok pa pa x small with e|e
        · exact ⟨0,fun _ => ⟨by omega,by simpa [mul,zero_add] using e⟩⟩
        exact ⟨1,fun _ => ⟨by omega,by simpa [mul,rightZero] using e⟩⟩
      have h : B a (delta (a.f x) (a.f 0)) := Or.inr
        ⟨x,0,⟨fit,by omega,by rw [reg.1,zero_add,delta_spec]⟩,by omega⟩
      obtain ⟨i,hi,e⟩ := cap _ h
      exact ⟨i,fun _ => ⟨hi,(delta_eq _ _ _).mp e⟩⟩
    exact ⟨0,fun h => False.elim (fit h)⟩
  let f := fun x => (get x).choose
  have spec (x) (h : x≤N) : f x≤q a ∧ a.f x=mul d (f x)+a.f 0 := (get x).choose_spec h
  have same (x j) (hx : x≤N) (hj : j≤q a) (eq : a.f x=mul d j+a.f 0) : f x=j := by
    obtain ⟨le,he⟩ := spec x hx
    have hit := cancelR _ _ _ (he.symm.trans eq)
    rcases Nat.lt_trichotomy (f x) j with lt|e|lt
    · exact False.elim (inj _ _ lt (by omega) hit)
    · exact e
    exact False.elim (inj _ _ lt (by omega) hit.symm)
  let x := fun i => if i=q a then N else i*(a.r+1)
  have fit (i) (hi : i≤q a) : x i≤N := by
    have := sampleFit reg hi
    unfold x
    split <;> omega
  have endp : f N=q a := by
    have eq := regularChain (c:=q a) (r:=a.r) (a:=a) (d:=d) ⟨rfl,rfl,reg,straight⟩
      (fun u v lt le => inj _ _ lt (by omega)) x fit (by
        intro i j lt le
        have := Nat.mul_le_mul_right (a.r+1) lt
        rw [Nat.succ_mul] at this
        have := sampleFit reg le
        unfold x
        split <;> split <;> omega) (q a) (by omega)
    apply same _ _ (by omega) (by omega)
    simpa [x,show 0≠q a by omega] using eq
  refine ⟨f,⟨same 0 0 (by omega) (by omega) (zero_add _).symm,
    fun x hx => endp.symm ▸ (spec x hx).1,?_⟩,endp,fun x hx => (spec x hx).2⟩
  intro j hj
  rw [endp] at hj
  have v := sampleFit reg hj
  exact ⟨_,v,same _ _ v hj ((delta_eq _ _ _).mp (pa j hj))⟩

variable {a : Row G}

def High (d : G) (a : Row G) := a.r≤30 ∧ Exact d a

theorem reverse (inj : Long d) (bd : Bounded d a) (h : High d a)
    {k : Nat} (lo : 1≤k) (hi : k≤7) :
    ∃ x y, Step a (mul (-d) k) x y ∧ y+a.r≤x+(a.r+1)*k := by
  obtain ⟨eq,reg,_,f,fill,top,re⟩ := decoded inj bd h.2
  have fit : 8≤q a := by
    rw [reg.2.1,Nat.le_div_iff_mul_le (by omega)]
    have := h.1
    omega
  have no : ¬IntervalRows.Flat 255 (a.r+1+1) f := by
    rintro ⟨x,y,hx,hy,same,gap⟩
    exact a.sep x y hx (by omega) (by rw [re _ hx,re _ hy,same])
  obtain ⟨x,y,hx,hy,e,amount⟩ := IntervalRows.reverseGap fill no (by omega) lo (by omega)
  refine ⟨x,y,⟨hx,hy,?_⟩,by omega⟩
  rw [reg.1,zero_add,re _ hx,re _ hy,←e,Nat.add_comm (f x),mul_add,←add_assoc,
    ←add_assoc,add_comm (mul (-d) _),opposite,zero_add]

#print axioms decoded
#print axioms reverse
end Slope.Grid
