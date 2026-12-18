import LiftUnit
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q : Nat} {p q : List Duo} {i j : Duo}

theorem congrDiff {c : Int} : x%c=y%c ↔ c ∣ x-y :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.trans Int.dvd_iff_emod_eq_zero.symm

theorem congrPlus {c w : Int} (h : x%c=y%c) (k : z%c=w%c) : (x+z)%c=(y+w)%c := by
  rw [Int.add_emod,h,k,←Int.add_emod]

theorem congrDown {c w : Int} (h : x%c=y%c) (e : w ∣ c) : x%w=y%w :=
  congrDiff.mpr (Int.dvd_trans e (congrDiff.mp h))

theorem congrMinus {c : Int} (h : x%c=y%c) : (-x)%c=(-y)%c :=
  congrDiff.mpr (by rw [show -x- -y= -(x-y) by omega];exact Int.dvd_neg.mpr (congrDiff.mp h))

theorem wideTravel {p : List Duo} (h : Calibrated Q s) (l : Within (pack p) s)
    (all : ∀ i∈p, FullPair i) :
    Same (pack p) (travel p) (510*(p.length:Int)) ∧
      (travel p-8*(p.length:Int))%(16*(Q:Int))=0 := by
  induction p with
  | nil => exact ⟨⟨_,_,_,_,_,.nil,.nil,rfl,by simp⟩,by simp [travel]⟩
  | cons f p ih =>
    have m : Present s f :=
      Within.trans (s:=[f.left,f.right]) (t:=pack (f::p)) ⟨pack p,List.Perm.refl _⟩ l
    have e := h.law f m
    have r : Within (pack p) s :=
      Within.trans (t:=pack (f::p)) ⟨[f.left,f.right],List.perm_append_comm⟩ l
    obtain ⟨a,c⟩ := ih r (fun i b => all i (by simp [b]))
    have q := Same.append (all f (by simp)) a
    rw [travel,List.length_cons,show 510*((p.length+1:Nat):Int)=510+510*(p.length:Int) by omega]
    refine ⟨q,?_⟩
    rw [show f.step+travel p-8*((p.length+1:Nat):Int)=f.step-8+(travel p-8*(p.length:Int)) by omega]
    apply Int.dvd_iff_emod_eq_zero.mp
    exact Int.dvd_add (congrDiff.mp (e.trans (Int.emod_eq_of_lt (by decide)
      (show (8:Int)<16*Q by have := h.big;omega)).symm)) (Int.dvd_iff_emod_eq_zero.mpr c)

theorem widePad (h : Calibrated Q (s++t)) (l : s.length≤16) (M : Same s d a)
    (low : -255*(s.length:Int)≤a) (m : Nat) (b : Q≤2*m) (c : 2*m≤3*Q)
    (large : 4*(s.length+2*m)+14≤2^k)
    (div : ∀ x : Int, (x-8*(m:Int))%(16*(Q:Int))=0 → (2:Int)^k ∣ d+x) : False := by
  have := h.big
  have cap := h.size
  rw [List.length_append] at cap
  have u : Within t (s++t) := ⟨s,List.perm_append_comm⟩
  obtain ⟨p,n,f,v,z⟩ := h.toTightFit.get u m (by omega)
  have j := h.toTightFit.reorder (t:=(s++pack p)++v)
    (by rw [List.append_assoc]; exact z.append_left _)
  obtain ⟨r,e⟩ := wideTravel (p:=p) h (Within.trans ⟨v,z⟩ u) f
  have v' := M.append r
  rw [n] at e v'
  exact v'.rule (k:=k) j (by rw [List.length_append,packSize,n];omega)
    (.inl (by rw [List.length_append,packSize,n];exact large)) (div _ e)

#print axioms widePad
end RegisterLimit.Readout
