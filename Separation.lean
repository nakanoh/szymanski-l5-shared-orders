module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace Separation

abbrev D := Fin 7
abbrev I := Fin 10
abbrev Rank := Equiv.Perm D
abbrev Tag := D × D → Bool
abbrev V := Tag × (D → Bool)

def words : I → ℕ := fun a => [0, 1, 30, 25, 24, 107, 103, 39, 23, 43][a.val]'(by exact a.isLt)
def v (a : I) (j : D) : Bool := (words a).testBit j.val
def mate : I → I := fun a => [5, 6, 7, 8, 9, 0, 1, 2, 3, 4][a.val]'(by exact a.isLt)
def color : I → Fin 3 := fun a => [0, 1, 0, 1, 2, 0, 1, 0, 1, 2][a.val]'(by exact a.isLt)

def compatible (a b : I) : Prop :=
  ∀ j, v a j = v b j ∨ v (mate a) j = v (mate b) j

def adj (a b : I) : Prop :=
  (a.val + 1) % 5 = b.val % 5 ∨ (b.val + 1) % 5 = a.val % 5

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

theorem v_inj : Function.Injective v := by
  intro a b h
  have t : ∀ a b : I, (∀ j, v a j = v b j) → a = b := by decide
  exact t a b (congrFun h)

theorem comp_adj : ∀ a b : I, a ≠ b → compatible a b → adj a b := by
  unfold compatible adj
  decide

theorem adjacent_color : ∀ a b : I, adj a b → color a ≠ color b := by
  unfold adj
  decide

theorem no_triangle : ∀ a b c : I, adj a b → adj b c → ¬ adj a c := by
  unfold adj
  decide

def tag (p : Rank) : Tag := fun z => decide (p z.1 = z.2)
theorem tag_inj : Function.Injective tag := by
  intro p q h
  apply Equiv.ext
  intro j
  have e := congrFun h (j, p j)
  symm
  simpa [tag] using e.symm

noncomputable def decode : Tag → Rank := Function.invFun tag

@[simp] theorem decode_tag (p : Rank) : decode (tag p) = p :=
  Function.leftInverse_invFun tag_inj p

noncomputable def point (z : Tag × I) : V :=
  (z.1, fun j => v z.2 (decode z.1 j))

theorem point_inj : Function.Injective point := by
  rintro ⟨l,a⟩ ⟨s,b⟩ h
  have e : l = s := congrArg Prod.fst h
  subst s
  have t : a = b := by
    apply v_inj
    funext i
    simpa [point] using congrFun (congrArg Prod.snd h) ((decode l).symm i)
  rw [t]

noncomputable def label : V → Tag × I := Function.invFun point

@[simp] theorem label_point (z : Tag × I) : label (point z) = z :=
  Function.leftInverse_invFun point_inj z

noncomputable def dest (x : V) : V := by
  classical
  exact if point (label x) = x then point ((label x).1, mate (label x).2) else x

@[simp] theorem dest_point (l : Tag) (a : I) :
    dest (point (l,a)) = point (l,mate a) := by
  simp [dest]

theorem dest_inv : Function.Involutive dest := by
  intro x
  by_cases h : point (label x) = x
  · obtain ⟨l,a,hx⟩ : ∃ l a, point (l,a) = x := ⟨(label x).1,(label x).2,h⟩
    have t : ∀ i : I, mate (mate i) = i := by decide
    rw [← hx, dest_point, dest_point, t]
  · simp [dest, h]

noncomputable def perm : Equiv.Perm V := ⟨dest, dest, dest_inv, dest_inv⟩

theorem tag_fixed (x : V) : (dest x).1 = x.1 := by
  by_cases h : point (label x) = x
  · obtain ⟨l,a,hx⟩ : ∃ l a, point (l,a) = x := ⟨(label x).1,(label x).2,h⟩
    rw [← hx, dest_point]
    rfl
  · simp [dest,h]

/-- Ranks are the relative order on the seven coordinates that may flip. -/
def active (p : Rank) (x : V) (i : D) (t : V) : Prop :=
  x.2 i ≠ (dest x).2 i ∧ x.1 = t.1 ∧
  ∀ j, (if p j < p i then (dest x).2 j else x.2 j) = t.2 j

def collide (p : Rank) (x y : V) : Prop :=
  ∃ i t, active p x i t ∧ active p y i t

theorem related {p : Rank} {x y : V} (d : x ≠ y) (h : collide p x y) :
    adj (label x).2 (label y).2 := by
  obtain ⟨i,t,⟨hx,tx,fx⟩,⟨hy,ty,fy⟩⟩ := h
  have mem : ∀ u : V, u.2 i ≠ (dest u).2 i → ∃ l a, point (l,a) = u := by
    intro u hu
    by_cases e : point (label u) = u
    · exact ⟨(label u).1,(label u).2,e⟩
    · simp [dest,e] at hu
  obtain ⟨l,a,rfl⟩ := mem x hx
  obtain ⟨s,b,rfl⟩ := mem y hy
  have g : l = s := tx.trans ty.symm
  subst s
  simp only [label_point]
  refine comp_adj a b (fun e => d (by rw [e])) ?_
  intro j
  let k := (decode l).symm j
  have w := (fx k).trans (fy k).symm
  by_cases e : p k < p i
  · right
    simp only [ite_eq_left e, dest_point] at w
    simpa [point,k] using w
  · left
    simp only [ite_eq_right e] at w
    simpa [point,k] using w

noncomputable def class3 (x : V) := color (label x).2

theorem three_suffice (p : Rank) (x y : V) (d : x ≠ y) (h : collide p x y) :
    class3 x ≠ class3 y := adjacent_color _ _ (related d h)

theorem load_at_most_two (p : Rank) (x y z : V) (i : D) (t : V)
    (a : active p x i t) (b : active p y i t) (c : active p z i t)
    (d : x ≠ y) (e : y ≠ z) : x = z := by
  by_contra f
  exact no_triangle _ _ _ (related (p := p) d ⟨i,t,a,b⟩)
    (related (p := p) e ⟨i,t,b,c⟩) (related (p := p) f ⟨i,t,a,c⟩)

def cycleEdge (a b : I) (i : D) : Prop :=
  v a i ≠ v (mate a) i ∧ v b i ≠ v (mate b) i ∧
  ∀ j, (if j < i then v (mate a) j else v a j) =
    (if j < i then v (mate b) j else v b j)

noncomputable def vertex (p : Rank) (a : I) := point (tag p,a)

theorem lift_edge (p : Rank) (a b : I) (i : D) (h : cycleEdge a b i) :
    collide p (vertex p a) (vertex p b) := by
  refine ⟨p.symm i, (tag p,fun j => if p j < i then v (mate a) (p j) else v a (p j)), ?_, ?_⟩
  · refine ⟨?_, rfl, ?_⟩
    · simp only [vertex, dest_point]
      simpa [point] using h.1
    · intro j
      simp only [vertex,dest_point,Equiv.apply_symm_apply]
      simp [point]
  · refine ⟨?_, rfl, ?_⟩
    · simp only [vertex, dest_point]
      simpa [point] using h.2.1
    · intro j
      simp only [vertex,dest_point,Equiv.apply_symm_apply]
      simpa [point] using (h.2.2 (p j)).symm

theorem vertex_inj (p : Rank) : Function.Injective (vertex p) := by
  intro a b h
  have e : (tag p,a) = (tag p,b) := point_inj h
  exact congrArg Prod.snd e

theorem load_at_least_two (p : Rank) : ∃ x y, x ≠ y ∧ collide p x y := by
  refine ⟨vertex p 0, vertex p 1, ?_, lift_edge p 0 1 1 (by unfold cycleEdge; decide)⟩
  intro h
  exact (show (0 : I) ≠ 1 by decide) (vertex_inj p h)

theorem two_impossible (p : Rank) (c : V → Fin 2)
    (h : ∀ x y, x ≠ y → collide p x y → c x ≠ c y) : False := by
  have E : ∀ a b i, a ≠ b → cycleEdge a b i → c (vertex p a) ≠ c (vertex p b) :=
    fun a b i d g => h _ _ (fun e => d (vertex_inj p e)) (lift_edge p a b i g)
  have T : ∀ a b c d e : Fin 2, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
    intros
    omega
  exact T _ _ _ _ _ (E 0 1 1 (by decide) (by unfold cycleEdge; decide))
    (E 1 2 5 (by decide) (by unfold cycleEdge; decide))
    (E 2 3 3 (by decide) (by unfold cycleEdge; decide))
    (E 3 4 1 (by decide) (by unfold cycleEdge; decide))
    (E 4 0 5 (by decide) (by unfold cycleEdge; decide))

def LoadLE (p : Rank) (n : ℕ) : Prop :=
  ∀ i t, ∃ c : {x : V // active p x i t} → Fin n, Function.Injective c

def ClassesLE (p : Rank) (n : ℕ) : Prop :=
  ∃ c : V → Fin n, ∀ x y, x ≠ y → collide p x y → c x ≠ c y

theorem load_upper (p : Rank) : LoadLE p 2 := by
  classical
  intro i t
  by_cases h : ∃ a, active p a i t
  · obtain ⟨a,ha⟩ := h
    refine ⟨fun x => if x.val = a then 0 else 1, ?_⟩
    rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    apply Subtype.ext
    change x = y
    change (if x = a then (0 : Fin 2) else 1) = (if y = a then 0 else 1) at e
    by_cases ex : x = a
    · by_cases ey : y = a
      · exact ex.trans ey.symm
      · rw [ite_eq_left ex,ite_eq_right ey] at e
        exact False.elim ((by decide : (0 : Fin 2) ≠ 1) e)
    · by_cases ey : y = a
      · rw [ite_eq_right ex,ite_eq_left ey] at e
        exact False.elim ((by decide : (1 : Fin 2) ≠ 0) e)
      · by_contra d
        exact ey (load_at_most_two p y x a i t hy hx ha (Ne.symm d) ex)
  · refine ⟨fun _ => 0, ?_⟩
    intro x y _
    exact False.elim (h ⟨x.val,x.property⟩)

theorem load_lower (p : Rank) (n : ℕ) (h : LoadLE p n) : 2 ≤ n := by
  obtain ⟨x,y,d,i,t,hx,hy⟩ := load_at_least_two p
  obtain ⟨c,hc⟩ := h i t
  let a : {u : V // active p u i t} := ⟨x,hx⟩
  let b : {u : V // active p u i t} := ⟨y,hy⟩
  by_contra hn
  have e : c a = c b := by
    apply Fin.ext
    have ha := (c a).isLt
    have hb := (c b).isLt
    omega
  exact d (congrArg Subtype.val (hc e))

theorem classes_lower (p : Rank) (n : ℕ) (h : ClassesLE p n) : 3 ≤ n := by
  obtain ⟨c,hc⟩ := h
  by_contra hn
  have bound : n ≤ 2 := by omega
  let d : V → Fin 2 := fun x => ⟨(c x).val, Nat.lt_of_lt_of_le (c x).isLt bound⟩
  apply two_impossible p d
  intro x y hxy e he
  apply hc x y hxy e
  apply Fin.ext
  exact congrArg (@Fin.val 2) he

theorem separation (k : ℕ) (menu : Fin (k+1) → Rank) :
    IsLeast {n : ℕ | ∃ j, LoadLE (menu j) n} 2 ∧
    IsLeast {n : ℕ | ∃ j, ClassesLE (menu j) n} 3 := by
  constructor
  · refine ⟨⟨0,load_upper (menu 0)⟩, ?_⟩
    rintro n ⟨j,h⟩
    exact load_lower _ _ h
  · refine ⟨⟨0,class3,three_suffice (menu 0)⟩, ?_⟩
    rintro n ⟨j,h⟩
    exact classes_lower _ _ h

end Separation
