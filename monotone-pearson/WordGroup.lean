import WordFive
namespace TripleSearch

namespace OcticGroup
abbrev Point := Fin 8
abbrev Map8 := Point → Point
abbrev Family := Map8 → Prop

def swap (a b : Point) : Map8 :=
  fun i => if i=a then b else if i=b then a else i

theorem involution (a b : Point) : swap a b ∘ swap a b = id := by
  funext i
  by_cases h : a=b
  · subst b
    by_cases x : i=a <;> simp [swap,x]
  by_cases x : i=a
  · subst i; simp [swap,Ne.symm h]
  by_cases y : i=b
  · subst i; simp [swap,Ne.symm h]
  simp [swap,x,y]

structure Action (G : Family) : Prop where
  mult : ∀ {f g : Map8}, G f → G g → G (f ∘ g)
  inverse : ∀ {f}, G f → ∃ g, G g ∧ g ∘ f=id ∧ f ∘ g=id
  trans : ∀ a b : Point, ∃ f, G f ∧ f a=b

/-- Consequence of a cycle of type 1+7. -/
def stabilizes (G : Family) (a : Point) :=
  ∀ i j : Point, i≠a → j≠a → ∃ f, G f ∧ f a=a ∧ f i=j

/-- A two-cycle and the remaining points on cycles dividing three. -/
def twothree (G : Family) :=
  ∃ (a b : Point) (g : Map8), G g ∧ a≠b ∧ g a=b ∧ g b=a ∧
    ∀ i, i≠a → i≠b → g (g (g i))=i

variable {G : Family}

theorem hasSwap (h : Action G) (u : twothree G) :
    ∃ a b, a≠b ∧ G (swap a b) := by
  obtain ⟨a,b,g,p,d,x,y,z⟩ := u
  have e : swap a b=g ∘ g ∘ g := by
    funext i
    by_cases q : i=a
    · subst i; simp [swap,x,y]
    by_cases r : i=b
    · subst i; simp [swap,d.symm,x,y]
    simp [swap,q,r,z i q r]
  exact ⟨a,b,d,e.symm ▸ h.mult p (h.mult p p)⟩

theorem fixesAll (h : Action G) {w : Point} (u : stabilizes G w) (a : Point) :
    stabilizes G a := by
  obtain ⟨g,d,p⟩ := h.trans w a
  obtain ⟨f,e,l,r⟩ := h.inverse d
  have rev (i : Point) : g (f i)=i := congrFun r i
  have anti (i : Point) (m : i≠a) : f i≠w := by
    intro x; apply m; rw [←rev i,x,p]
  intro i j x y
  obtain ⟨s,t,v,z⟩ := u (f i) (f j) (anti i x) (anti j y)
  have fw : f a=w := by rw [←p]; exact congrFun l w
  exact ⟨g ∘ s ∘ f,h.mult d (h.mult t e),by simp [fw,v,p],by simp [z,rev]⟩

theorem allSwaps (h : Action G) (u : twothree G)
    (v : ∃ w, stabilizes G w) (i j : Point) (neq : i≠j) :
    G (swap i j) := by
  obtain ⟨w,z⟩ := v
  obtain ⟨a,b,n,q⟩ := hasSwap h u
  obtain ⟨r,d,t⟩ := h.trans a i
  obtain ⟨r',_,l,_⟩ := h.inverse d
  have y : r b≠i := by
    intro p
    have e : r' (r a)=a := congrFun l a
    have f : r' (r b)=b := congrFun l b
    rw [t] at e; rw [p] at f
    exact n (e.symm.trans f)
  obtain ⟨s,m,k,o⟩ := fixesAll h z i (r b) j y neq.symm
  let g := s ∘ r
  have member : G g := h.mult m d
  have ga : g a=i := by simp [g,t,k]
  have gb : g b=j := o
  obtain ⟨f,mem,L,R⟩ := h.inverse member
  have undo (x : Point) : g (f x)=x := congrFun R x
  have fi : f i=a := by rw [←ga]; exact congrFun L a
  have fj : f j=b := by rw [←gb]; exact congrFun L b
  have eq : swap i j=g ∘ swap a b ∘ f := by
    funext x
    by_cases xi : x=i
    · subst x; simp [swap,fi,gb]
    by_cases xj : x=j
    · subst x; simp [swap,fj,neq.symm,n.symm,ga]
    have fa : f x≠a := by intro p; apply xi; rw [←undo x,p,ga]
    have fb : f x≠b := by intro p; apply xj; rw [←undo x,p,gb]
    simp [swap,xi,xj,fa,fb,undo]
  rw [eq]; exact h.mult member (h.mult q mem)

#print axioms hasSwap
#print axioms fixesAll
#print axioms allSwaps
end OcticGroup
end TripleSearch
