import JointSum
namespace TripleSearch.Joint
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def enlarge (p : Int) (x : Band) : Band := ⟨p*x.x,p*x.u,p*x.v⟩

theorem resize {x : Band} {p F R : Int} (pp : 0≤p) (bound : p*p*F≤R*R)
    (ok : Valid F x) : Valid (R*R) (enlarge p x) := by
  obtain ⟨xp,xx,xu,xv,uv⟩ := ok
  refine ⟨Int.mul_nonneg pp xp,?_,Int.mul_le_mul_of_nonneg_left xu pp,
    Int.mul_le_mul_of_nonneg_left xv pp,?_⟩
  · have z := Int.mul_le_mul_of_nonneg_left xx (RampEnergy.sqn p)
    rw [show p*p*(x.x*x.x)=p*x.x*(p*x.x) by ac_rfl] at z
    exact Int.le_trans z bound
  have z := Int.mul_le_mul_of_nonneg_left uv (RampEnergy.sqn p)
  rw [show p*p*(x.u*x.v)=p*x.u*(p*x.v) by ac_rfl,Int.mul_left_comm _ 4] at z
  exact Int.le_trans z (by omega)

theorem scaling (xs : List Band) (p b : Int) (pp : 0≤p)
    (ord : xs.Pairwise (Apart b)) :
    (xs.map (enlarge p)).Pairwise (Apart b) ∧ mass (xs.map (enlarge p))=p*mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons r xs ih =>
    obtain ⟨h,g⟩ := List.pairwise_cons.mp ord
    obtain ⟨s,e⟩ := ih g
    constructor
    · rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,s⟩
      intro a ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
      obtain ⟨u,v⟩ := h y hy
      simp only [Apart,enlarge,Int.mul_left_comm (b*b) p]
      exact ⟨Int.mul_le_mul_of_nonneg_left u pp, Int.mul_le_mul_of_nonneg_left v pp⟩
    change p*r.x+mass (xs.map (enlarge p))=p*(r.x+mass xs)
    rw [e,Int.mul_add]

theorem rational (xs : List Band) {p R b F : Int} (bp : 2≤b)
    (ok : ∀ r ∈ xs, Valid F r) (ord : xs.Pairwise (Apart b))
    (pp : 0≤p) (rp : 0<R) (price : p*p*F≤R*R) :
    b*(p*mass xs)≤(b+8)*R := by
  obtain ⟨order,eq⟩ := scaling xs p b pp ord
  have v : ∀ r ∈ xs.map (enlarge p), Valid (R*R) r := by
    intro r hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    exact resize pp price (ok _ hy)
  have l := linear bp rp _ v order 0 (by omega) (by
    intro r hr
    obtain ⟨xp,_,xu,_⟩ := v _ hr
    exact Int.mul_nonneg (by omega) (by omega))
  rw [eq,Int.add_zero] at l
  exact l

#print axioms resize
#print axioms scaling
#print axioms rational
end TripleSearch.Joint
