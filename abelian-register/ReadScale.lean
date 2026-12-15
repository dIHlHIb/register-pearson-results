import ReadGain
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

theorem reachEnds (n : s.length=256) (hit : Run s x z b) :
    (∃ a m, Run s a m b ∧ a≤255) ∧ (∃ a m, Run s a m b ∧ 65025≤a) := by
  obtain ⟨f,t,j,len,_,p,_,v⟩ := anchor n (fun _ => 0)
  have lift (a m d) (u : Run t a m d) : ∃ a' m', Run s a' m' b ∧ a≤a' ∧ a'≤255+a := by
    by_cases eq : xor (f.bit 0) d=b
    · exact ⟨_,_,eq ▸ p _ _ _ (Run.cons 0 (by decide) u),by omega,by omega⟩
    rcases v with ⟨i,le,e⟩|no
    · have r : xor (f.bit i) d=b := by
        cases a : f.bit i <;> cases w : f.bit 0 <;> cases d <;> cases b <;>
          simp_all only [Bool.false_xor,Bool.true_xor,Bool.not_true,Bool.not_false] <;> contradiction
      exact ⟨_,_,r ▸ p _ _ _ (Run.cons i le u),by omega,by omega⟩
    exact False.elim (eq ((p _ _ _ (Run.cons 0 (by decide) u)).fixed hit no))
  obtain ⟨a,c,l⟩ := uniform t 0 (by decide)
  obtain ⟨d,e,r⟩ := uniform t 255 (by decide)
  obtain ⟨u,k,f,_,lo⟩ := lift _ _ _ l
  obtain ⟨v,m,g,hi,_⟩ := lift _ _ _ r
  rw [len] at hi
  exact ⟨⟨u,k,f,by omega⟩,⟨v,m,g,by omega⟩⟩

theorem rawRange (ok : Works s U V D) (pos : 0≤U) (n : s.length=256)
    (small : D≤6526) (hit : Run s x z b) :
    51≤U ∧ 52≥U ∧ 5303≤V b ∧ V b≤6781 := by
  have bound (m : Int) : 0≤U*(m%1024) ∧ U*(m%1024)≤U*1023 := by
    exact ⟨Int.mul_nonneg pos (by omega),Int.mul_le_mul_of_nonneg_left (by omega) pos⟩
  obtain ⟨⟨a,m,h,l⟩,⟨d,k,q,u⟩⟩ := reachEnds n hit
  have := ok _ _ _ h
  have := ok _ _ _ q
  have := bound m
  have := bound k
  have := maxGain ok n small
  omega

def Small (s : List Row) (K : Int) :=
  ∀ x y z w b c, Run s x z b → Run s y w c → x≤y+255 → y≤x+255 →
    -511≤(K+z)%1024-(K+w)%1024 ∧ (K+z)%1024-(K+w)%1024≤511

theorem smallStep (ok : Works s U V D) (pos : 0≤U) (n : s.length=256)
    (small : D≤6526) : Small s 0 := by
  intro x y z w b c h r l u
  obtain ⟨p,q,v,a⟩ := rawRange ok pos n small h
  have := rawRange ok pos n small r
  have hx := ok _ _ _ h
  have hy := ok _ _ _ r
  simp only [Int.zero_add]
  rcases show U=51 ∨ U=52 by omega with e|e <;> subst U <;> omega

#print axioms rawRange
#print axioms smallStep

end RegisterLimit.Readout
