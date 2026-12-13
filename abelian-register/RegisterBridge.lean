import UniqueSum
import Counting

/-! The cyclic register on exactly M residues uses the usual addition on
`Fin M`. The group dictionary is explicit so that ordinary uses of Fin keep
their standard instances. -/
namespace RegisterBridge

def cyclicGroup (M : Nat) [NeZero M] : UniqueSum.Group (Fin M) where
  toAdd := inferInstance
  toZero := inferInstance
  neg a := Fin.ofNat' M (M - a.val)
  add_assoc a b c := by
    apply Fin.ext
    simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext
    simp only [Fin.val_add, Nat.add_comm a.val b.val]
  zero_add := Fin.zero_add
  neg_add a := by
    apply Fin.ext
    change (Fin.ofNat' M (M - a.val) + a).val = (0 : Fin M).val
    rw [Fin.val_add, Fin.val_ofNat', Nat.mod_add_mod,
      Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self, Fin.val_zero]
  elems := List.finRange M
  nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hlt he
    have e := congrArg Fin.val he
    simp [List.finRange, List.getElem_ofFn] at e
    omega
  complete a := List.mem_ofFn.mpr ⟨a, rfl⟩

theorem order (M : Nat) [NeZero M] :
    (cyclicGroup M).elems.length = M := List.length_finRange

theorem card_univ (M : Nat) [NeZero M] :
    @UniqueSum.card (Fin M) (cyclicGroup M) (fun _ => True) = M := by
  classical
  unfold UniqueSum.card
  rw [List.filter_eq_self.mpr (by intros; simp)]
  exact order M

theorem groupOfPositive (M : Nat) (hM : 0 < M) :
    ∃ group : UniqueSum.Group (Fin M), group.elems.length = M := by
  letI : NeZero M := ⟨Nat.ne_of_gt hM⟩
  exact ⟨cyclicGroup M, order M⟩

/-- The sum of residues injected one at a time is ordinary integer sum modulo M. -/
theorem list_sum_val (M : Nat) [NeZero M] (xs : List Nat) :
    ((xs.map (Fin.ofNat' M)).sum).val = xs.sum % M := by
  induction xs with
  | nil => simp [Fin.val_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Fin.val_add, Fin.val_ofNat', ih]
    exact (Nat.add_mod x xs.sum M).symm

def accum {G : Type} [Add G] [Zero G] : Nat → (Nat → G) → G
  | 0, _ => 0
  | k + 1, x => x k + accum k x

theorem accum_val (M : Nat) [NeZero M] (t : Nat) (f : Nat → Nat) :
    (accum t (fun i => Fin.ofNat' M (f i))).val = Counting.count t f % M := by
  induction t with
  | zero => simp [accum, Counting.count, Fin.val_zero]
  | succ t ih =>
    simp only [accum, Counting.count, Fin.val_add, Fin.val_ofNat', ih]
    rw [← Nat.add_mod, Nat.add_comm]

theorem accum_no_wrap (M : Nat) [NeZero M] (t : Nat) (f : Nat → Nat)
    (fits : Counting.count t f < M) :
    (accum t (fun i => Fin.ofNat' M (f i))).val = Counting.count t f := by
  rw [accum_val, Nat.mod_eq_of_lt fits]

#print axioms cyclicGroup
#print axioms card_univ
#print axioms groupOfPositive
#print axioms list_sum_val
#print axioms accum_val
#print axioms accum_no_wrap

end RegisterBridge
